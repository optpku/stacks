module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.DualNumberUnder
public import ReasLib.AlgebraicGeometry.FormalDeformation.AutomorphismFunctor

/-!
# Identity-tangent spaces of automorphism functors

The identity-restriction subgroup of dual-number automorphisms carries the
pullback-defined addition and epsilon-scaling action. Under the
Rim-Schlessinger condition these give a vector space whose addition equals
automorphism multiplication. Mathlib's multiplication of automorphisms reverses
categorical composition order; commutativity makes the two conventions agree.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open CategoryTheory.Limits
open ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber Chosen ArtinianLocalAlgCat

variable (p : F ⥤ ArtinianLocalAlgCat Λ k)

/-- The selected dual-number pushforward of `x`, i.e. the fibre object
`(A → k[ε])_* x` whose automorphisms carry `T_id Aut(x)`. -/
abbrev idTangentSpaceObj [p.op.IsFibered] (x : F) : p.Fiber (dualNumber Λ k) :=
  pushforwardObj p (toResidue (p.obj x) ≫ residueToDualNumber Λ k) (ofObj p x)

/-- `idTangentSpaceObj` is the selected pushforward along `dualNumberUnder`. -/
theorem idTangentSpaceObj_eq [p.op.IsFibered] (x : F) :
    idTangentSpaceObj p x =
      pushforwardObj p (dualNumberUnder (p.obj x)).hom (ofObj p x) := rfl

/-- Automorphisms restricting to the identity are closed under multiplication,
identity, and inversion. -/
theorem idTangentSpace_laws [IsFibered.InGroupoids p.op] (x : F) :
    (∀ α β : Aut (idTangentSpaceObj p x),
      pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) α = 1 → pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) β = 1 →
      pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) (α * β) = 1) ∧
    pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) 1 = 1 ∧
    (∀ α : Aut (idTangentSpaceObj p x),
      pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) α = 1 → pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) α⁻¹ = 1) := sorry

/-- The identity-tangent space `T_id Aut(x)` is the fibre of `autFunctor p x` over
`A → k` inside `Aut ((A → k[ε])_* x)`. -/
def idTangentSpace [IsFibered.InGroupoids p.op] (x : F) :
    Subgroup (Aut (idTangentSpaceObj p x)) where
  carrier :=
    {α | pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) α =
      (1 : Aut (pushforwardObj p (toResidue (p.obj x)) (ofObj p x)))}
  mul_mem' := (idTangentSpace_laws p x).1 _ _
  one_mem' := (idTangentSpace_laws p x).2.1
  inv_mem' := (idTangentSpace_laws p x).2.2 _

/-- Membership in `idTangentSpace` is the identity-fibre condition for
`autFunctor.map` along `dualNumberToResidueUnder`. -/
theorem mem_idTangentSpace [IsFibered.InGroupoids p.op] (x : F)
    (α : Aut (idTangentSpaceObj p x)) :
    α ∈ idTangentSpace p x ↔
      pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) α =
        (1 : Aut (pushforwardObj p (toResidue (p.obj x)) (ofObj p x))) := Iff.rfl

/-- The underlying set of `idTangentSpace` is the identity fibre of `autFunctor`. -/
theorem idTangentSpace_def [IsFibered.InGroupoids p.op] (x : F) :
    (idTangentSpace p x : Set (Aut (idTangentSpaceObj p x))) =
      {α | pushforwardAut p (dualNumberToResidueUnder (p.obj x)) (ofObj p x) α =
        (1 : Aut (pushforwardObj p (toResidue (p.obj x)) (ofObj p x)))} := rfl

/-- Two identity-restriction automorphisms have the same residue restriction. -/
theorem idTangentSpaceAddPair_condition [IsFibered.InGroupoids p.op] {x : F}
    (α β : idTangentSpace p x) :
    (autFunctor p x).map (dualNumberToResidueUnder (p.obj x)) α.val =
      (autFunctor p x).map (dualNumberToResidueUnder (p.obj x)) β.val :=
  α.property.trans β.property.symm

/-- A matching pair of identity-tangent automorphisms, as an element of the type
pullback of the two dual-number restrictions. -/
def idTangentSpaceAddPair [IsFibered.InGroupoids p.op] {x : F}
    (α β : idTangentSpace p x) :
    Types.PullbackObj
      ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x)))
      ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x))) :=
  ⟨⟨α.val, β.val⟩, idTangentSpaceAddPair_condition p α β⟩

/-- The second epsilon inclusion sends `a + b ε` to `(a, a + b ε)`. -/
def idTangentSpaceAddSectionSnd :
    dualNumber Λ k ⟶ dualNumberPullback (dualNumber Λ k) := by
  let hom : (dualNumber Λ k).carrier →ₐ[Λ]
      (dualNumberPullback (dualNumber Λ k)).carrier :=
    AlgHom.codRestrict
      (AlgHom.prod
        (((TrivSqZeroExt.inlAlgHom k k k).restrictScalars Λ).comp
          (dualNumberToResidue Λ k).hom)
        (AlgHom.id Λ (dualNumber Λ k).carrier)) _ (by intro value; rfl)
  have localness : IsLocalHom hom := by
    refine ⟨fun value h => ?_⟩
    exact h.map (AlgHom.pullbackSnd
      (toResidue (dualNumber Λ k)).hom (dualNumberToResidue Λ k).hom)
  refine ArtinianLocalAlgCat.Hom.of hom localness ?_
  apply AlgHom.ext
  intro value
  obtain ⟨value, rfl⟩ := IsLocalRing.residue_surjective value
  rfl

/-- Both epsilon inclusions respect the constant structure map from `A`. -/
theorem idTangentSpaceAddSections_under (A : ArtinianLocalAlgCat Λ k) :
    (dualNumberUnder A).hom ≫ dualNumberPullbackSection (dualNumber Λ k) =
        (dualNumberPullbackUnder A).hom ∧
      (dualNumberUnder A).hom ≫ idTangentSpaceAddSectionSnd =
        (dualNumberPullbackUnder A).hom := by
  constructor
  · exact Category.assoc _ _ _
  · have hom_ext {B C : ArtinianLocalAlgCat Λ k} (f g : B ⟶ C)
        (h : f.hom = g.hom) : f = g := by
      rcases f with ⟨f, hf, hf'⟩
      rcases g with ⟨g, hg, hg'⟩
      cases h
      rfl
    apply hom_ext
    apply AlgHom.ext
    intro value
    rfl

/-- The inclusion of the first epsilon direction, in the under-category. -/
def idTangentSpaceAddSectionFstUnder (A : ArtinianLocalAlgCat Λ k) :
    dualNumberUnder A ⟶ dualNumberPullbackUnder A :=
  Under.homMk (dualNumberPullbackSection (dualNumber Λ k))
    (idTangentSpaceAddSections_under A).1

/-- The inclusion of the second epsilon direction, in the under-category. -/
def idTangentSpaceAddSectionSndUnder (A : ArtinianLocalAlgCat Λ k) :
    dualNumberUnder A ⟶ dualNumberPullbackUnder A :=
  Under.homMk idTangentSpaceAddSectionSnd (idTangentSpaceAddSections_under A).2

/-- Glue a matching pair using the two epsilon inclusions, removing the common
constant part before pushing the second automorphism forward. -/
def idTangentSpaceAddInverse [IsFibered.InGroupoids p.op] (x : F)
    (pair : Types.PullbackObj
      ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x)))
      ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x)))) :
    (autFunctor p x).obj (dualNumberPullbackUnder (p.obj x)) := by
  let α : Aut (idTangentSpaceObj p x) := pair.val.1
  let β : Aut (idTangentSpaceObj p x) := pair.val.2
  let constant : Aut (idTangentSpaceObj p x) :=
    pushforwardAut p (dualNumberSMulUnder (p.obj x) 0) (ofObj p x) α
  exact pushforwardAut p (idTangentSpaceAddSectionFstUnder (p.obj x)) (ofObj p x) α *
    pushforwardAut p (idTangentSpaceAddSectionSndUnder (p.obj x)) (ofObj p x)
      (constant⁻¹ * β)

/-- The explicit gluing formula is inverse to restriction to the two epsilon
projections. Injectivity uses (RS); no inverse is selected from this assertion. -/
theorem idTangentSpaceAddInverse_laws [HasRimSchlessinger p] (x : F) :
    Function.LeftInverse (idTangentSpaceAddInverse p x)
      (autFunctorComparison p x
        (dualNumberToResidueUnder (p.obj x)) (dualNumberToResidueUnder (p.obj x))
        (dualNumberPullbackFstUnder (p.obj x)) (dualNumberPullbackSndUnder (p.obj x))
        (isPullback_dualNumberUnder (p.obj x))) ∧
    Function.RightInverse (idTangentSpaceAddInverse p x)
      (autFunctorComparison p x
        (dualNumberToResidueUnder (p.obj x)) (dualNumberToResidueUnder (p.obj x))
        (dualNumberPullbackFstUnder (p.obj x)) (dualNumberPullbackSndUnder (p.obj x))
        (isPullback_dualNumberUnder (p.obj x))) := by
  let A := p.obj x
  -- Expose the automorphism groups for typeclass inference in this proof.
  let G : Under A ⥤ Type w :=
    { obj := fun U => Aut (pushforwardObj p U.hom (ofObj p x))
      map := fun f => TypeCat.ofHom (pushforwardAut p f (ofObj p x))
      map_id := fun U => (autFunctor p x).map_id U
      map_comp := fun f g => (autFunctor p x).map_comp f g }
  let z := dualNumberSMulUnder A (0 : k)
  let s₁ := idTangentSpaceAddSectionFstUnder A
  let s₂ := idTangentSpaceAddSectionSndUnder A
  let π₁ := dualNumberPullbackFstUnder A
  let π₂ := dualNumberPullbackSndUnder A
  let r := dualNumberToResidueUnder A
  let i : residueUnder A ⟶ dualNumberUnder A :=
    Under.homMk (residueToDualNumber Λ k) rfl
  have hom_ext {B C : ArtinianLocalAlgCat Λ k} (f g : B ⟶ C)
      (h : f.hom = g.hom) : f = g := by
    rcases f with ⟨f, hf, hf'⟩
    rcases g with ⟨g, hg, hg'⟩
    cases h
    rfl
  have sections : s₁ ≫ π₁ = 𝟙 _ ∧ s₁ ≫ π₂ = z ∧
      s₂ ≫ π₁ = z ∧ s₂ ≫ π₂ = 𝟙 _ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      apply Under.UnderMorphism.ext <;> apply hom_ext <;> apply AlgHom.ext <;> intro a
    · rfl
    · exact TrivSqZeroExt.ext rfl (zero_mul a.snd).symm
    · exact TrivSqZeroExt.ext rfl (zero_mul a.snd).symm
    · rfl
  have hz : z ≫ z = z := by
    apply Under.UnderMorphism.ext
    apply hom_ext
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · rfl
    · change (0 : k) * (0 * a.snd) = 0 * a.snd
      simp
  have hri : r ≫ i = z := by
    apply Under.UnderMorphism.ext
    apply hom_ext
    apply AlgHom.ext
    intro a
    exact TrivSqZeroExt.ext rfl (zero_mul a.snd).symm
  have comp {U V W : Under A} (f : U ⟶ V) (g : V ⟶ W) (a : G.obj U) :
      G.map g (G.map f a) = G.map (f ≫ g) a :=
    (congrArg (fun h : G.obj U ⟶ G.obj W => h.hom'.toFun a) (G.map_comp f g)).symm
  let mapHom {U V : Under A} (f : U ⟶ V) : G.obj U →* G.obj V :=
    { toFun := G.map f
      map_one' := autFunctor.map_one p x f
      map_mul' := autFunctor.map_mul p x f }
  have mul {U V : Under A} (f : U ⟶ V) (a b : G.obj U) :
      G.map f (a * b) = G.map f a * G.map f b := (mapHom f).map_mul a b
  have inv {U V : Under A} (f : U ⟶ V) (a : G.obj U) :
      G.map f a⁻¹ = (G.map f a)⁻¹ := (mapHom f).map_inv a
  have right_inv : Function.RightInverse (idTangentSpaceAddInverse p x)
      (autFunctorComparison p x r r π₁ π₂ (isPullback_dualNumberUnder A)) := by
    intro pair
    let α : G.obj (dualNumberUnder A) := pair.val.1
    let β : G.obj (dualNumberUnder A) := pair.val.2
    have matching : G.map z α = G.map z β := by
      rw [← hri, ← comp r i, ← comp r i]
      exact congrArg (G.map i) pair.property
    apply Subtype.ext
    apply Prod.ext
    · change G.map π₁ (G.map s₁ α *
          G.map s₂ ((G.map z α)⁻¹ * β)) = α
      rw [mul π₁, comp s₁ π₁, comp s₂ π₁, sections.1, sections.2.2.1]
      simp only [G.map_id, types_id_apply]
      rw [mul z, inv z, comp z z, hz, ← matching, inv_mul_cancel, mul_one]
    · change G.map π₂ (G.map s₁ α *
          G.map s₂ ((G.map z α)⁻¹ * β)) = β
      rw [mul π₂, comp s₁ π₂, comp s₂ π₂, sections.2.1, sections.2.2.2]
      simp only [G.map_id, types_id_apply]
      exact mul_inv_cancel_left _ _
  have injective := (HasRimSchlessinger.autFunctorComparison_bijective p x
    r r π₁ π₂ (isPullback_dualNumberUnder A)
    (dualNumberToResidueUnder_surjective A)).injective
  exact ⟨right_inv.leftInverse_of_injective injective, right_inv⟩

/-- The (RS) comparison equivalence for the dual-number square in `Under (p.obj x)`,
with its inverse given by the two epsilon inclusions. -/
def idTangentSpaceAddEquiv [HasRimSchlessinger p] (x : F) :
    (autFunctor p x).obj (dualNumberPullbackUnder (p.obj x)) ≃
      Types.PullbackObj
        ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x)))
        ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x))) where
  toFun := autFunctorComparison p x
    (dualNumberToResidueUnder (p.obj x)) (dualNumberToResidueUnder (p.obj x))
    (dualNumberPullbackFstUnder (p.obj x)) (dualNumberPullbackSndUnder (p.obj x))
    (isPullback_dualNumberUnder (p.obj x))
  invFun := idTangentSpaceAddInverse p x
  left_inv := (idTangentSpaceAddInverse_laws p x).1
  right_inv := (idTangentSpaceAddInverse_laws p x).2

/-- The inverse comparison computes by gluing along the epsilon inclusions. -/
theorem idTangentSpaceAddEquiv_symm_apply [HasRimSchlessinger p] (x : F)
    (pair : Types.PullbackObj
      ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x)))
      ((autFunctor p x).map (dualNumberToResidueUnder (p.obj x)))) :
    (idTangentSpaceAddEquiv p x).symm pair = idTangentSpaceAddInverse p x pair := rfl

/-- The inverse pullback comparison followed by epsilon addition restricts to
the identity-restriction subgroup. -/
theorem idTangentSpaceAdd_mem [HasRimSchlessinger p] {x : F}
    (α β : idTangentSpace p x) :
    (autFunctor p x).map (dualNumberSumUnder (p.obj x))
      ((idTangentSpaceAddEquiv p x).symm (idTangentSpaceAddPair p α β)) ∈
        idTangentSpace p x := sorry

/-- Addition of identity-tangent automorphisms, via the (RS) inverse and
`dualNumberSumUnder`. -/
def idTangentSpaceAdd [HasRimSchlessinger p] {x : F}
    (α β : idTangentSpace p x) : idTangentSpace p x :=
  ⟨(autFunctor p x).map (dualNumberSumUnder (p.obj x))
      ((idTangentSpaceAddEquiv p x).symm (idTangentSpaceAddPair p α β)),
    idTangentSpaceAdd_mem p α β⟩

/-- `idTangentSpaceAdd` applies `autFunctor.map dualNumberSumUnder` to the (RS) inverse
of the matching pair. -/
theorem idTangentSpaceAdd_spec [HasRimSchlessinger p] {x : F}
    (α β : idTangentSpace p x) :
    (idTangentSpaceAdd p α β).val =
      (autFunctor p x).map (dualNumberSumUnder (p.obj x))
        ((idTangentSpaceAddEquiv p x).symm (idTangentSpaceAddPair p α β)) := rfl

/-- Epsilon scaling preserves automorphisms with identity residue restriction. -/
theorem idTangentSpaceSMul_mem [IsFibered.InGroupoids p.op] {x : F}
    (r : k) (α : idTangentSpace p x) :
    (autFunctor p x).map (dualNumberSMulUnder (p.obj x) r) α.val ∈
      idTangentSpace p x := sorry

/-- Scalar multiplication of identity-tangent automorphisms by dual-number scaling. -/
def idTangentSpaceSMul [IsFibered.InGroupoids p.op] {x : F}
    (r : k) (α : idTangentSpace p x) : idTangentSpace p x :=
  ⟨(autFunctor p x).map (dualNumberSMulUnder (p.obj x) r) α.val,
    idTangentSpaceSMul_mem p r α⟩

/-- `idTangentSpaceSMul r α` is `autFunctor.map` of `dualNumberSMulUnder r`. -/
theorem idTangentSpaceSMul_spec [IsFibered.InGroupoids p.op] {x : F}
    (r : k) (α : idTangentSpace p x) :
    (idTangentSpaceSMul p r α).val =
      (autFunctor p x).map (dualNumberSMulUnder (p.obj x) r) α.val := rfl

/-- Zero in the identity-tangent space is the identity automorphism. -/
instance instZero_idTangentSpace [IsFibered.InGroupoids p.op] (x : F) :
    Zero (idTangentSpace p x) where
  zero := 1

/-- The additive zero of `idTangentSpace` is the group identity. -/
theorem idTangentSpace_zero_eq_one [IsFibered.InGroupoids p.op] (x : F) :
    (0 : idTangentSpace p x) = 1 := rfl

/-- Negation on the identity-tangent space is inversion in `Aut`. -/
instance instNeg_idTangentSpace [IsFibered.InGroupoids p.op] (x : F) :
    Neg (idTangentSpace p x) where
  neg α := α⁻¹

/-- Additive inverse in `idTangentSpace` is the group inverse. -/
theorem idTangentSpace_neg_eq_inv [IsFibered.InGroupoids p.op] (x : F)
    (α : idTangentSpace p x) :
    -α = α⁻¹ := rfl

/-- Addition on `idTangentSpace`. -/
instance instAdd_idTangentSpace [HasRimSchlessinger p] (x : F) :
    Add (idTangentSpace p x) where
  add := idTangentSpaceAdd p

/-- Scalar multiplication on `idTangentSpace`. -/
instance instSMul_idTangentSpace [IsFibered.InGroupoids p.op] (x : F) :
    SMul k (idTangentSpace p x) where
  smul := idTangentSpaceSMul p

/-- The pullback-defined addition, identity zero, and inversion negation satisfy
the commutative additive group laws. -/
theorem idTangentSpace_addCommGroup_laws [HasRimSchlessinger p] (x : F) :
    (∀ α β γ : idTangentSpace p x, (α + β) + γ = α + (β + γ)) ∧
    (∀ α : idTangentSpace p x, 0 + α = α) ∧
    (∀ α : idTangentSpace p x, α + 0 = α) ∧
    (∀ α : idTangentSpace p x, -α + α = 0) ∧
    (∀ α β : idTangentSpace p x, α + β = β + α) := sorry

/-- The additive group structure on `T_id Aut(x)`. -/
instance instAddCommGroup_idTangentSpace [HasRimSchlessinger p] (x : F) :
    AddCommGroup (idTangentSpace p x) where
  add_assoc := (idTangentSpace_addCommGroup_laws p x).1
  zero_add := (idTangentSpace_addCommGroup_laws p x).2.1
  add_zero := (idTangentSpace_addCommGroup_laws p x).2.2.1
  nsmul := nsmulRec
  neg_add_cancel := (idTangentSpace_addCommGroup_laws p x).2.2.2.1
  zsmul := zsmulRec
  add_comm := (idTangentSpace_addCommGroup_laws p x).2.2.2.2

/-- Epsilon scaling satisfies the module laws for the pullback-defined addition. -/
theorem idTangentSpace_module_laws [HasRimSchlessinger p] (x : F) :
    (∀ α : idTangentSpace p x, (1 : k) • α = α) ∧
    (∀ r s : k, ∀ α : idTangentSpace p x, (r * s) • α = r • s • α) ∧
    (∀ r : k, r • (0 : idTangentSpace p x) = 0) ∧
    (∀ r : k, ∀ α β : idTangentSpace p x, r • (α + β) = r • α + r • β) ∧
    (∀ r s : k, ∀ α : idTangentSpace p x, (r + s) • α = r • α + s • α) ∧
    (∀ α : idTangentSpace p x, (0 : k) • α = 0) := sorry

/-- The natural `k`-vector space structure on `T_id Aut(x)`. -/
instance instModule_idTangentSpace [HasRimSchlessinger p] (x : F) :
    Module k (idTangentSpace p x) where
  one_smul := (idTangentSpace_module_laws p x).1
  mul_smul := (idTangentSpace_module_laws p x).2.1
  smul_zero := (idTangentSpace_module_laws p x).2.2.1
  smul_add := (idTangentSpace_module_laws p x).2.2.2.1
  add_smul := (idTangentSpace_module_laws p x).2.2.2.2.1
  zero_smul := (idTangentSpace_module_laws p x).2.2.2.2.2

/-- Addition in the identity-tangent `k`-module agrees with composition in `Aut`. -/
theorem idTangentSpace_add_eq_mul [HasRimSchlessinger p] {x : F}
    (α β : idTangentSpace p x) : α + β = α * β := sorry

/-- In particular, composition of identity-tangent automorphisms is commutative. -/
theorem idTangentSpace_mul_comm [HasRimSchlessinger p] {x : F}
    (α β : idTangentSpace p x) : α * β = β * α := by
  calc
    α * β = α + β := (idTangentSpace_add_eq_mul p α β).symm
    _ = β + α := add_comm α β
    _ = β * α := idTangentSpace_add_eq_mul p β α

end CategoryTheory.Functor
