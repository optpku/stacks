module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.GroupScheme.Action
public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# Weighted 𝔾ₘ-action on infinite affine space

This module constructs the affine space `U = Spec(k[x_i | i : ℕ])` over a field `k`, the
weighted coaction `x_i ↦ T^(p^i) ⊗ x_i`, the induced action of `𝔾ₘ` over `Spec k`, and the
quotient stack `[U / 𝔾ₘ]`.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalLeftAction TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine

/-- The coordinate ring `k[x_i | i : ℕ]` of infinite affine space. -/
abbrev coordRing (k : Type u) [Field k] : Type u :=
  MvPolynomial ℕ k

/-- The base scheme `S = Spec k`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- Infinite affine space `U = Spec(k[x_i | i : ℕ])` as a scheme over `Spec k`. -/
def affineSpace (k : Type u) [Field k] : Over (base k) :=
  OverSpec.affine (CommRingCat.ofHom (algebraMap k (coordRing k)))

/-- The underlying scheme of `affineSpace k` is `Spec` of the coordinate ring. -/
theorem affineSpace_left (k : Type u) [Field k] :
    (affineSpace k).left = Spec (CommRingCat.of (coordRing k)) := by
  rfl

/-- The structure morphism of `affineSpace k` is induced by `algebraMap k (coordRing k)`. -/
theorem affineSpace_hom (k : Type u) [Field k] :
    (affineSpace k).hom = Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))) := by
  rfl

/-- The weighted Laurent coaction `x_i ↦ T^(p^i) ⊗ x_i` on the coordinate ring. -/
def coaction (k : Type u) [Field k] (p : ℕ) :
    coordRing k →ₐ[k] LaurentPolynomial k ⊗[k] coordRing k :=
  MvPolynomial.aeval fun i ↦ LaurentPolynomial.T (p ^ i : ℤ) ⊗ₜ[k] MvPolynomial.X i

/-- The coaction sends the coordinate `x_i` to `T^(p^i) ⊗ x_i`. -/
theorem coaction_X (k : Type u) [Field k] (p i : ℕ) :
    coaction k p (MvPolynomial.X i) =
      LaurentPolynomial.T (p ^ i : ℤ) ⊗ₜ[k] (MvPolynomial.X i : coordRing k) := by
  simp [coaction]

/-- The domain `𝔾ₘ[Spec k] ×_Spec k U` of the scheme-level weighted action. -/
def actionDomain (k : Type u) [Field k] : Over (base k) :=
  (𝔾ₘ[base k]).X ⊗ affineSpace k

/-- The unit pulled back from `𝔾ₘ[Spec k]` along the first projection of `actionDomain`. -/
def actionDomainUnit (k : Type u) [Field k] : Γ((actionDomain k).left, ⊤)ˣ :=
  MultiplicativeGroup.baseChangeHomEquiv (base k) (actionDomain k)
    (fst (𝔾ₘ[base k]).X (affineSpace k))

/-- The coordinate ring map pulled back along the second projection of `actionDomain`. -/
def actionDomainCoord (k : Type u) [Field k] :
    coordRing k →+* Γ((actionDomain k).left, ⊤) :=
  (Scheme.homToSpecGlobalSectionsEquiv (actionDomain k).left
      (CommRingCat.of (coordRing k))
      (snd (𝔾ₘ[base k]).X (affineSpace k)).left).hom

/-- The ring map `k → Γ(actionDomain, ⊤)` induced by the structure morphism. -/
def actionDomainBase (k : Type u) [Field k] :
    k →+* Γ((actionDomain k).left, ⊤) :=
  (Scheme.homToSpecGlobalSectionsEquiv (actionDomain k).left (CommRingCat.of k)
      (actionDomain k).hom).hom

/-- The weighted action on global sections, sending `x_i` to `t^(p^i) x_i`. -/
def actionSections (k : Type u) [Field k] (p : ℕ) :
    coordRing k →+* Γ((actionDomain k).left, ⊤) :=
  MvPolynomial.eval₂Hom (actionDomainBase k) fun i ↦
    ((actionDomainUnit k ^ p ^ i : Γ((actionDomain k).left, ⊤)ˣ) : Γ((actionDomain k).left, ⊤)) *
      actionDomainCoord k (MvPolynomial.X i)

/-- The underlying scheme morphism of the weighted `𝔾ₘ`-action. -/
def actionHomLeft (k : Type u) [Field k] (p : ℕ) :
    (actionDomain k).left ⟶ (affineSpace k).left :=
  (Scheme.homToSpecGlobalSectionsEquiv (actionDomain k).left
      (CommRingCat.of (coordRing k))).symm
    (CommRingCat.ofHom (actionSections k p))

/-- Compatibility of `actionHomLeft` with the structure morphisms to `Spec k`. -/
private theorem actionHom_w (k : Type u) [Field k] (p : ℕ) :
    actionHomLeft k p ≫ (affineSpace k).hom = (actionDomain k).hom := by
  apply (ΓSpec.adjunction.homEquiv (actionDomain k).left
    (Opposite.op (CommRingCat.of k))).symm.injective
  change (ΓSpec.adjunction.homEquiv _ _).symm
    ((ΓSpec.adjunction.homEquiv _ _)
      (CommRingCat.ofHom (actionSections k p)).op ≫
        Scheme.Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))).op) = _
  rw [ΓSpec.adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
  suffices h : CommRingCat.ofHom (algebraMap k (coordRing k)) ≫
      CommRingCat.ofHom (actionSections k p) =
        homToSpecGlobalSectionsEquiv (actionDomain k).left (CommRingCat.of k)
          (actionDomain k).hom by
    exact congrArg Quiver.Hom.op h
  ext a
  change actionSections k p (algebraMap k (coordRing k) a) = actionDomainBase k a
  simp [actionSections, MvPolynomial.algebraMap_eq]

/-- The weighted action of `𝔾ₘ[Spec k]` on infinite affine space. -/
def actionHom (k : Type u) [Field k] (p : ℕ) : actionDomain k ⟶ affineSpace k :=
  Over.homMk (actionHomLeft k p) (actionHom_w k p)

/-- The underlying scheme map of `actionHom` is `actionHomLeft`. -/
theorem actionHom_left (k : Type u) [Field k] (p : ℕ) :
    (actionHom k p).left = actionHomLeft k p := by
  rfl

section ActionLaws

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false


private theorem sections_comp {X Y : Scheme.{u}} (R : CommRingCat.{u})
    (f : X ⟶ Y) (g : Y ⟶ Spec R) :
    homToSpecGlobalSectionsEquiv X R (f ≫ g) =
      homToSpecGlobalSectionsEquiv Y R g ≫ f.appTop := by
  exact congrArg Quiver.Hom.unop
    (ΓSpec.adjunction.homEquiv_naturality_left_symm f g)

private theorem sections_spec {X : Scheme.{u}} {R A : CommRingCat.{u}}
    (f : X ⟶ Spec A) (g : R ⟶ A) :
    homToSpecGlobalSectionsEquiv X R (f ≫ Spec.map g) =
      g ≫ homToSpecGlobalSectionsEquiv X A f := by
  exact congrArg Quiver.Hom.unop
    (ΓSpec.adjunction.homEquiv_naturality_right_symm f g.op)

private theorem coord_C (k : Type u) [Field k] {T : Over (base k)}
    (f : T ⟶ affineSpace k) (a : k) :
    (homToSpecGlobalSectionsEquiv T.left (.of (coordRing k)) f.left).hom
      (MvPolynomial.C a) =
    (homToSpecGlobalSectionsEquiv T.left (.of k) T.hom).hom a := by
  have h := sections_spec f.left (CommRingCat.ofHom (algebraMap k (coordRing k)))
  rw [← affineSpace_hom k, f.w] at h
  exact congrArg (fun e => e.hom a) h.symm

private theorem coord_action (k : Type u) [Field k] (p i : ℕ)
    {T : Over (base k)} (f : T ⟶ actionDomain k) :
    (homToSpecGlobalSectionsEquiv T.left (.of (coordRing k))
      (f ≫ actionHom k p).left).hom (MvPolynomial.X i) =
    ((MultiplicativeGroup.baseChangeHomEquiv (base k) T
      (f ≫ fst (𝔾ₘ[base k]).X (affineSpace k))) : Γ(T.left, ⊤)) ^ (p ^ i) *
    (homToSpecGlobalSectionsEquiv T.left (.of (coordRing k))
      (f ≫ snd (𝔾ₘ[base k]).X (affineSpace k)).left).hom (MvPolynomial.X i) := by
  rw [Over.comp_left, actionHom_left, sections_comp]
  rw [actionHomLeft, Equiv.apply_symm_apply]
  change f.left.appTop.hom (actionSections k p (MvPolynomial.X i)) = _
  rw [MultiplicativeGroup.baseChangeHomEquiv_comp]
  rw [Over.comp_left, sections_comp]
  simp only [actionSections, MvPolynomial.eval₂Hom_X', Units.val_pow_eq_pow_val, map_mul, map_pow]
  rfl

private theorem coord_ext (k : Type u) [Field k] {T : Over (base k)}
    (f g : T ⟶ affineSpace k)
    (h : ∀ i, (homToSpecGlobalSectionsEquiv T.left (.of (coordRing k)) f.left).hom
      (MvPolynomial.X i) =
      (homToSpecGlobalSectionsEquiv T.left (.of (coordRing k)) g.left).hom
      (MvPolynomial.X i)) : f = g := by
  apply Over.OverMorphism.ext
  apply (homToSpecGlobalSectionsEquiv T.left (.of (coordRing k))).injective
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [coord_C, coord_C]
  · exact h

private theorem units_one (k : Type u) [Field k] {T : Over (base k)}
    (f : T ⟶ 𝟙_ (Over (base k))) :
    MultiplicativeGroup.baseChangeHomEquiv (base k) T
      (f ≫ η[(𝔾ₘ[base k]).X]) = 1 := by
  have hf : f = toUnit T := toUnit_unique _ _
  rw [hf]
  exact (MultiplicativeGroup.baseChangeHomMulEquiv (base k) T).map_one

private theorem point_action_mul (k : Type u) [Field k] (p : ℕ)
    {T : Over (base k)} (g h : T ⟶ (𝔾ₘ[base k]).X) (x : T ⟶ affineSpace k) :
    lift (g * h) x ≫ actionHom k p =
      lift g (lift h x ≫ actionHom k p) ≫ actionHom k p := by
  apply coord_ext
  intro i
  rw [coord_action, coord_action]
  simp only [lift_fst, lift_snd]
  rw [coord_action]
  simp only [lift_fst, lift_snd]
  rw [show MultiplicativeGroup.baseChangeHomEquiv (base k) T (g * h) =
    MultiplicativeGroup.baseChangeHomEquiv (base k) T g *
      MultiplicativeGroup.baseChangeHomEquiv (base k) T h from
    (MultiplicativeGroup.baseChangeHomMulEquiv (base k) T).map_mul g h]
  simp only [Units.val_mul, mul_pow]
  exact mul_assoc _ _ _

/-- The identity-action law for the weighted `𝔾ₘ`-action. -/
private theorem actionHom_one_smul (k : Type u) [Field k] (p : ℕ) :
    η[(𝔾ₘ[base k]).X] ⊵ₗ affineSpace k ≫ actionHom k p =
      (λₗ (affineSpace k)).hom := by
  change η[(𝔾ₘ[base k]).X] ▷ affineSpace k ≫ actionHom k p =
    (λ_ (affineSpace k)).hom
  apply coord_ext
  intro i
  rw [coord_action]
  rw [whiskerRight_fst, whiskerRight_snd, units_one]
  simp only [Units.val_one, one_pow, one_mul, leftUnitor_hom]

/-- The multiplication-action law for the weighted `𝔾ₘ`-action. -/
private theorem actionHom_mul_smul (k : Type u) [Field k] (p : ℕ) :
    μ[(𝔾ₘ[base k]).X] ⊵ₗ affineSpace k ≫ actionHom k p =
      (αₗ (𝔾ₘ[base k]).X (𝔾ₘ[base k]).X (affineSpace k)).hom ≫
        (𝔾ₘ[base k]).X ⊴ₗ actionHom k p ≫ actionHom k p := by
  change μ[(𝔾ₘ[base k]).X] ▷ affineSpace k ≫ actionHom k p =
    (α_ (𝔾ₘ[base k]).X (𝔾ₘ[base k]).X (affineSpace k)).hom ≫
      (𝔾ₘ[base k]).X ◁ actionHom k p ≫ actionHom k p
  let G := (𝔾ₘ[base k]).X
  let U := affineSpace k
  have h := point_action_mul k p
    (fst (G ⊗ G) U ≫ fst G G)
    (fst (G ⊗ G) U ≫ snd G G) (snd (G ⊗ G) U)
  have hleft : μ[G] ▷ U =
      lift ((fst (G ⊗ G) U ≫ fst G G) * (fst (G ⊗ G) U ≫ snd G G))
        (snd (G ⊗ G) U) := by
    rw [CategoryTheory.Hom.mul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext <;> simp only [whiskerRight_fst,
      whiskerRight_snd, lift_fst, lift_snd]
  have hright : (α_ G G U).hom ≫ G ◁ actionHom k p =
      lift (fst (G ⊗ G) U ≫ fst G G)
        (lift (fst (G ⊗ G) U ≫ snd G G) (snd (G ⊗ G) U) ≫ actionHom k p) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd,
          lift_fst, lift_snd]
  rw [hleft, ← Category.assoc, hright]
  exact h

end ActionLaws

/-- The module-object structure of the weighted scheme-level action. -/
@[reducible]
def schemeActionModObj (k : Type u) [Field k] (p : ℕ) :
    ModObj (𝔾ₘ[base k]).X (affineSpace k) where
  smul := actionHom k p
  one_smul := actionHom_one_smul k p
  mul_smul := actionHom_mul_smul k p

/-- The weighted action of `𝔾ₘ[Spec k]` on infinite affine space, as a group-scheme action. -/
def schemeAction (k : Type u) [Field k] (p : ℕ) : GroupScheme.Action (𝔾ₘ[base k]).toGrp where
  X := affineSpace k
  mod := schemeActionModObj k p

/-- The object underlying `schemeAction` is infinite affine space. -/
theorem schemeAction_X (k : Type u) [Field k] (p : ℕ) :
    (schemeAction k p).X = affineSpace k := by
  rfl

/-- The stored scheme-level action morphism is `actionHom`. -/
theorem schemeAction_smul (k : Type u) [Field k] (p : ℕ) :
    (schemeAction k p).mod.smul = actionHom k p := by
  rfl

/-- The terminal algebraic space `Spec k` over itself. -/
def terminalSpace (k : Type u) [Field k] : AlgebraicSpace (base k) :=
  AlgebraicSpace.ofOver (Over.mk (𝟙 (base k)))

/-- The unique morphism from a scheme over `Spec k` to the identity object. -/
def toTerminal (k : Type u) [Field k] (T : Over (base k)) :
    T ⟶ Over.mk (𝟙 (base k)) :=
  Over.homMk T.hom (Category.comp_id T.hom)

/-- Infinite affine space as an algebraic space over the terminal algebraic space. -/
def affineAsOver (k : Type u) [Field k] : Over (terminalSpace k) :=
  Over.mk (AlgebraicSpace.ofOverMap (toTerminal k (affineSpace k)))

/-- The multiplicative group algebraic space `𝔾ₘ` over `Spec k`. -/
def multiplicativeGroup (k : Type u) [Field k] : GroupAlgebraicSpace (terminalSpace k) :=
  AlgebraicSpace.MultiplicativeGroup.groupSpace (terminalSpace k)

/-- The first factor of a point of `𝔾ₘ × U`, as a morphism into `𝔾ₘ[Spec k]`. -/
def actionPointGroup (k : Type u) [Field k] (T : (Over (base k))ᵒᵖ)
    (x : ((multiplicativeGroup k).X ⊗ affineAsOver k).left.functorOfPoints.obj T) :
    T.unop ⟶ (𝔾ₘ[base k]).X :=
  (AlgebraicSpace.productSnd (terminalSpace k)
      (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T
    ((fst (multiplicativeGroup k).X (affineAsOver k)).left.app T x)

/-- The second factor of a point of `𝔾ₘ × U`, as a morphism into infinite affine space. -/
def actionPointSpace (k : Type u) [Field k] (T : (Over (base k))ᵒᵖ)
    (x : ((multiplicativeGroup k).X ⊗ affineAsOver k).left.functorOfPoints.obj T) :
    T.unop ⟶ affineSpace k :=
  (snd (multiplicativeGroup k).X (affineAsOver k)).left.app T x

/-- The algebraic-space morphism `𝔾ₘ × U → U` induced by the weighted scheme-level action. -/
def actionSmulLeft (k : Type u) [Field k] (p : ℕ) :
    ((multiplicativeGroup k).X ⊗ affineAsOver k).left ⟶
      AlgebraicSpace.ofOver (affineSpace k) where
  app T :=
    ↾fun x ↦ lift (actionPointGroup k T x) (actionPointSpace k T x) ≫ actionHom k p
  naturality T T' f := by
    ext x
    have hg := NatTrans.naturality_apply
      ((fst (multiplicativeGroup k).X (affineAsOver k)).left ≫
        AlgebraicSpace.productSnd (terminalSpace k)
          (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))) f x
    have hs := NatTrans.naturality_apply
      (snd (multiplicativeGroup k).X (affineAsOver k)).left f x
    change lift (actionPointGroup k T'
      (((multiplicativeGroup k).X ⊗ affineAsOver k).left.functorOfPoints.map f x)) (actionPointSpace k T'
      (((multiplicativeGroup k).X ⊗ affineAsOver k).left.functorOfPoints.map f x)) ≫
      actionHom k p = f.unop ≫ (lift (actionPointGroup k T x)
        (actionPointSpace k T x) ≫ actionHom k p)
    rw [← Category.assoc, comp_lift]
    congr 2

/-- Evaluating `actionSmulLeft` acts by the scheme-level weighted action on paired points. -/
theorem actionSmulLeft_app (k : Type u) [Field k] (p : ℕ)
    {T : (Over (base k))ᵒᵖ}
    (x : ((multiplicativeGroup k).X ⊗ affineAsOver k).left.functorOfPoints.obj T) :
    (actionSmulLeft k p).app T x =
      lift (actionPointGroup k T x) (actionPointSpace k T x) ≫ actionHom k p := by
  rfl

/-- Compatibility of `actionSmulLeft` with the structure morphisms over the terminal algebraic
space. -/
private theorem actionSmul_w (k : Type u) [Field k] (p : ℕ) :
    actionSmulLeft k p ≫ (affineAsOver k).hom =
      ((multiplicativeGroup k).X ⊗ affineAsOver k).hom := by
  change (actionSmulLeft k p ≫ (affineAsOver k).hom :
    ((multiplicativeGroup k).X ⊗ affineAsOver k).left.functorOfPoints ⟶
      (terminalSpace k).functorOfPoints) = _
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  exact (Over.mkIdTerminal (X := base k)).hom_ext _ _

/-- The weighted action morphism in the slice over the terminal algebraic space. -/
def actionSmul (k : Type u) [Field k] (p : ℕ) :
    (multiplicativeGroup k).X ⊗ affineAsOver k ⟶ affineAsOver k :=
  Over.homMk (actionSmulLeft k p) (actionSmul_w k p)

section SpaceActionLaws

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false


private theorem point_action_one (k : Type u) [Field k] (p : ℕ)
    {T : Over (base k)} (x : T ⟶ affineSpace k) :
    lift (1 : T ⟶ (𝔾ₘ[base k]).X) x ≫ actionHom k p = x := by
  letI := schemeActionModObj k p
  exact _root_.one_smul (T ⟶ (𝔾ₘ[base k]).X) x

private theorem actionSmul_comp_app (k : Type u) [Field k] (p : ℕ)
    {E : Over (terminalSpace k)} (f : E ⟶ (multiplicativeGroup k).X ⊗ affineAsOver k)
    (T : (Over (base k))ᵒᵖ) (x : E.left.functorOfPoints.obj T) :
    (f ≫ actionSmul k p).left.app T x =
      lift (((f ≫ fst (multiplicativeGroup k).X (affineAsOver k)).left ≫
        AlgebraicSpace.productSnd (terminalSpace k)
          (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x)
        ((f ≫ snd (multiplicativeGroup k).X (affineAsOver k)).left.app T x) ≫
          actionHom k p := by
  rfl

private theorem actionPointGroup_one_app (k : Type u) [Field k]
    {E : Over (terminalSpace k)} (f : E ⟶ 𝟙_ (Over (terminalSpace k)))
    (T : (Over (base k))ᵒᵖ) (x : E.left.functorOfPoints.obj T) :
    (((f ≫ η[(multiplicativeGroup k).X]).left ≫
      AlgebraicSpace.productSnd (terminalSpace k)
        (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x :
        T.unop ⟶ (𝔾ₘ[base k]).X) = (1 : T.unop ⟶ (𝔾ₘ[base k]).X) := by
  change (((f ≫ AlgebraicSpace.MultiplicativeGroup.oneHom (terminalSpace k)).left ≫
      AlgebraicSpace.productSnd (terminalSpace k)
        (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x :
        T.unop ⟶ (𝔾ₘ[base k]).X) = (1 : T.unop ⟶ (𝔾ₘ[base k]).X)
  simp only [Over.comp_left, AlgebraicSpace.MultiplicativeGroup.oneHom_left, Category.assoc]
  erw [Limits.prod.lift_snd (C := (Over (base k))ᵒᵖ ⥤ Type u)]
  rfl

private theorem actionPointGroup_mul_app (k : Type u) [Field k]
    {E : Over (terminalSpace k)} (f : E ⟶ (multiplicativeGroup k).X ⊗ (multiplicativeGroup k).X)
    (T : (Over (base k))ᵒᵖ) (x : E.left.functorOfPoints.obj T) :
    (((f ≫ μ[(multiplicativeGroup k).X]).left ≫
      AlgebraicSpace.productSnd (terminalSpace k)
        (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x) =
      lift (((f ≫ fst _ _).left ≫ AlgebraicSpace.productSnd (terminalSpace k)
        (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x)
        (((f ≫ snd _ _).left ≫ AlgebraicSpace.productSnd (terminalSpace k)
        (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x) ≫
          μ[(𝔾ₘ[base k]).X] := by
  change (((f ≫ AlgebraicSpace.MultiplicativeGroup.mulHom (terminalSpace k)).left ≫
      AlgebraicSpace.productSnd (terminalSpace k)
        (AlgebraicSpace.MultiplicativeGroup.ofScheme (base k))).app T x) = _
  simp only [Over.comp_left, AlgebraicSpace.MultiplicativeGroup.mulHom_left, Category.assoc]
  erw [Limits.prod.lift_snd (C := (Over (base k))ᵒᵖ ⥤ Type u)]
  rfl

/-- The identity-action law for the algebraic-space weighted action. -/
private theorem actionSmul_one_smul (k : Type u) [Field k] (p : ℕ) :
    η[(multiplicativeGroup k).X] ⊵ₗ affineAsOver k ≫ actionSmul k p =
      (λₗ (affineAsOver k)).hom := by
  change η[(multiplicativeGroup k).X] ▷ affineAsOver k ≫ actionSmul k p =
    (λ_ (affineAsOver k)).hom
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rw [actionSmul_comp_app, whiskerRight_fst, whiskerRight_snd, actionPointGroup_one_app]
  rw [leftUnitor_hom]
  exact point_action_one k p _

/-- The multiplication-action law for the algebraic-space weighted action. -/
private theorem actionSmul_mul_smul (k : Type u) [Field k] (p : ℕ) :
    μ[(multiplicativeGroup k).X] ⊵ₗ affineAsOver k ≫ actionSmul k p =
      (αₗ (multiplicativeGroup k).X (multiplicativeGroup k).X (affineAsOver k)).hom ≫
        (multiplicativeGroup k).X ⊴ₗ actionSmul k p ≫ actionSmul k p := by
  change μ[(multiplicativeGroup k).X] ▷ affineAsOver k ≫ actionSmul k p =
    (α_ (multiplicativeGroup k).X (multiplicativeGroup k).X (affineAsOver k)).hom ≫
      (multiplicativeGroup k).X ◁ actionSmul k p ≫ actionSmul k p
  rw [← Category.assoc]
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rw [actionSmul_comp_app, actionSmul_comp_app, whiskerRight_fst, whiskerRight_snd, actionPointGroup_mul_app]
  simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst, whiskerLeft_snd]
  rw [← Category.assoc, actionSmul_comp_app]
  simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
  exact point_action_mul k p _ _ _

end SpaceActionLaws

/-- The module-object structure of the weighted algebraic-space action. -/
@[reducible]
def actionModObj (k : Type u) [Field k] (p : ℕ) :
    ModObj (multiplicativeGroup k).X (affineAsOver k) where
  smul := actionSmul k p
  one_smul := actionSmul_one_smul k p
  mul_smul := actionSmul_mul_smul k p

/-- The weighted action of `𝔾ₘ` on infinite affine space, as an action of a group algebraic
space. -/
def action (k : Type u) [Field k] (p : ℕ) (hp : Nat.Prime p) :
    GroupAlgebraicSpace.Action (multiplicativeGroup k) where
  X := affineAsOver k
  mod := actionModObj k p

/-- The stored action morphism of `action` is `actionSmul`. -/
theorem action_smul (k : Type u) [Field k] (p : ℕ) (hp : Nat.Prime p) :
    (action k p hp).mod.smul = actionSmul k p := by
  rfl

/-- The action groupoid of the weighted `𝔾ₘ`-action on infinite affine space. -/
def groupoid (k : Type u) [Field k] (p : ℕ) (hp : Nat.Prime p) :
    GroupoidAlgebraicSpace (terminalSpace k) :=
  GroupoidAlgebraicSpace.ofAction (multiplicativeGroup k) (action k p hp)

/-- The quotient stack `𝒳 = [U / 𝔾ₘ]` of the weighted action. -/
def stack (k : Type u) [Field k] (p : ℕ) (hp : Nat.Prime p) :
    GroupoidsOver (base k) :=
  GroupoidAlgebraicSpace.SmallQuotient.quotientStack (groupoid k p hp)

/-- The quotient stack `[U / 𝔾ₘ]` of the weighted action is an algebraic stack. -/
instance instAlgebraicStack (k : Type u) [Field k] (p : ℕ) (hp : Nat.Prime p) :
    AlgebraicStack (stack k p hp) := sorry

/-- The atlas `U ⟶ [U / 𝔾ₘ]` of the weighted quotient stack. -/
def atlas (k : Type u) [Field k] (p : ℕ) (hp : Nat.Prime p) :
    (AlgebraicSpace.ofOver (affineSpace k)).toGroupoids ⟶ stack k p hp :=
  GroupoidAlgebraicSpace.SmallQuotient.atlas (groupoid k p hp)

end AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine
