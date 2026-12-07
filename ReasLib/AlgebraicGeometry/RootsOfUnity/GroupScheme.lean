module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import ReasLib.AlgebraicGeometry.RootsOfUnity.Scheme

/-!
# The roots-of-unity group scheme

This module represents the group-valued roots-of-unity functor by an affine commutative group
scheme, identifies its multiplication on coordinate rings, and constructs arbitrary base changes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry CategoryTheory.MonObj TensorProduct CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.RootsOfUnity

/-- The commutative group of `n`th roots of unity in the global sections of an object over `S`. -/
def functorOfPointsObj (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (T : (Over S)ᵒᵖ) : CommGrpCat.{u} :=
  CommGrpCat.of (rootsOfUnity n Γ((unop T).left, ⊤))

/-- Pullback of global sections induces the map on groups of roots of unity. -/
def functorOfPointsMap (S : Scheme.{u}) (n : ℕ) [NeZero n]
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    functorOfPointsObj S n T ⟶ functorOfPointsObj S n T' :=
  CommGrpCat.ofHom
    (restrictRootsOfUnity (Scheme.Γ.map f.unop.left.op).hom n)

/-- Pullback of roots of unity preserves identity morphisms. -/
theorem functorOfPointsMap_id (S : Scheme.{u}) (n : ℕ) [NeZero n]
    (T : (Over S)ᵒᵖ) :
    functorOfPointsMap S n (𝟙 T) = 𝟙 (functorOfPointsObj S n T) := by
  ext ζ
  rfl

/-- Pullback of roots of unity preserves composition. -/
theorem functorOfPointsMap_comp (S : Scheme.{u}) (n : ℕ) [NeZero n]
    {T T' T'' : (Over S)ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') :
    functorOfPointsMap S n (f ≫ g) =
      functorOfPointsMap S n f ≫ functorOfPointsMap S n g := by
  ext ζ
  rfl

/-- The commutative-group-valued functor of `n`th roots of unity over a scheme. -/
def functorOfPoints (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    (Over S)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj := functorOfPointsObj S n
  map := functorOfPointsMap S n
  map_id := functorOfPointsMap_id S n
  map_comp := functorOfPointsMap_comp S n

/-- The roots-of-unity functor acts by restriction along pullback of global sections. -/
theorem functorOfPoints_map_apply (S : Scheme.{u}) (n : ℕ) [NeZero n]
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (ζ : rootsOfUnity n Γ((unop T).left, ⊤)) :
    (functorOfPoints S n).map f ζ =
      restrictRootsOfUnity (Scheme.Γ.map f.unop.left.op).hom n ζ := rfl

/-- Naturality of affine point classification for roots of unity over `Spec(ULift ℤ)`. -/
theorem functorOfPoints_homEquiv_comp (n : ℕ) [NeZero n]
    {T T' : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))} (f : T ⟶ T')
    (g : T' ⟶ overInt.{u} n) :
    HomOver.equiv n T (f ≫ g) =
      (functorOfPoints (Spec (CommRingCat.of (ULift.{u} ℤ))) n ⋙
        forget CommGrpCat).map f.op (HomOver.equiv n T' g) := by
  exact HomOver.equiv_naturality n f g

/-- The integral roots-of-unity functor is represented by its affine quotient scheme. -/
def functorOfPointsRepresentableBy (n : ℕ) [NeZero n] :
    (functorOfPoints (Spec (CommRingCat.of (ULift.{u} ℤ))) n ⋙
      forget CommGrpCat).RepresentableBy (overInt.{u} n) where
  homEquiv := HomOver.equiv n _
  homEquiv_comp := functorOfPoints_homEquiv_comp n

/-- The representing equivalence is distinguished-coordinate evaluation. -/
theorem functorOfPointsRepresentableBy_homEquiv (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
      (functorOfPointsRepresentableBy.{u} n).homEquiv = HomOver.equiv n T := rfl

/-- The canonical commutative-group-object structure induced by representability. -/
noncomputable instance instCommGrpObjOverInt (n : ℕ) [NeZero n] :
    CommGrpObj (overInt.{u} n) :=
  CommGrpObj.ofRepresentableBy (overInt.{u} n)
    (functorOfPoints (Spec (CommRingCat.of (ULift.{u} ℤ))) n)
    (functorOfPointsRepresentableBy.{u} n)

/-- The commutative group scheme of `n`th roots of unity over `Spec(ULift ℤ)`. -/
def groupScheme (n : ℕ) [NeZero n] :
    CommGrp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :=
  { X := overInt.{u} n }

notation3:max "μₙ " n:arg => AlgebraicGeometry.RootsOfUnity.groupScheme n
notation3:max "μ₃" => AlgebraicGeometry.RootsOfUnity.groupScheme 3

/-- The underlying object of the integral roots-of-unity group scheme is `overInt n`. -/
theorem groupScheme_X (n : ℕ) [NeZero n] : (μₙ n : CommGrp _).X = overInt.{u} n := rfl

/-- The underlying scheme of the integral roots-of-unity group scheme is the quotient spectrum. -/
theorem groupScheme_left (n : ℕ) [NeZero n] :
    (μₙ n : CommGrp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))).X.left =
      Spec (CommRingCat.of (coordinateRing.{u} n)) := rfl

namespace HomOver

/-- Distinguished-coordinate evaluation respects multiplication of affine points. -/
theorem root_mul (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (f g : T ⟶ overInt.{u} n) : root n T (f * g) = root n T f * root n T g := by
  exact ((yonedaGrpObjIsoOfRepresentableBy (overInt.{u} n)
    (functorOfPoints (Spec (CommRingCat.of (ULift.{u} ℤ))) n ⋙
      forget₂ CommGrpCat GrpCat)
    (functorOfPointsRepresentableBy.{u} n)).hom.app (op T)).hom.map_mul f g

/-- Affine points of the roots-of-unity scheme are multiplicatively equivalent to roots of unity. -/
def mulEquiv (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ overInt.{u} n) ≃* rootsOfUnity n Γ(T.left, ⊤) where
  toEquiv := equiv n T
  map_mul' := root_mul n T

/-- The forward map of `mulEquiv` is distinguished-coordinate evaluation. -/
theorem mulEquiv_apply (n : ℕ) [NeZero n]
    (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (f : T ⟶ overInt.{u} n) : mulEquiv n T f = root n T f := rfl

/-- The multiplicative affine point equivalence is natural under precomposition. -/
theorem mulEquiv_naturality (n : ℕ) [NeZero n]
    {T T' : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))} (g : T' ⟶ T)
    (f : T ⟶ overInt.{u} n) :
    mulEquiv n T' (g ≫ f) =
      restrictRootsOfUnity (Scheme.Γ.map g.left.op).hom n (mulEquiv n T f) :=
  equiv_naturality n g f

end HomOver

/-- Categorical multiplication is dual to the comultiplication sending `X` to `X ⊗ₜ X`. -/
theorem mul_eq_specMap_comul (n : ℕ) [NeZero n] :
    μ[overInt.{u} n].left =
      (pullbackSpecIso (ULift.{u} ℤ) (coordinateRing.{u} n) (coordinateRing.{u} n)).hom ≫
        Spec.map (CommRingCat.ofHom (CoordinateRing.comul.{u} n)) := by
  let A := coordinateRing.{u} n
  let X := overInt.{u} n
  let e := pullbackSpecIso (ULift.{u} ℤ) A A
  have hbase :
      CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A) ≫
          CommRingCat.ofHom (CoordinateRing.comul.{u} n) =
        CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (A ⊗[ULift.{u} ℤ] A)) := by
    exact CommRingCat.isInitial.hom_ext _ _
  have hw :
      (e.hom ≫ Spec.map (CommRingCat.ofHom (CoordinateRing.comul.{u} n))) ≫ X.hom =
        (X ⊗ X).hom := by
    change (e.hom ≫ Spec.map (CommRingCat.ofHom (CoordinateRing.comul.{u} n))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A)) = _
    rw [Category.assoc, ← Spec.map_comp, hbase]
    exact pullbackSpecIso_hom_base (ULift.{u} ℤ) A A
  let c : X ⊗ X ⟶ X := Over.homMk
    (e.hom ≫ Spec.map (CommRingCat.ofHom (CoordinateRing.comul.{u} n))) hw
  let γ : CommRingCat.of (A ⊗[ULift.{u} ℤ] A) ⟶ Γ((X ⊗ X).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[ULift.{u} ℤ] A))).inv ≫ e.hom.appTop
  have hl :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : A →ₐ[ULift.{u} ℤ]
            A ⊗[ULift.{u} ℤ] A).toRingHom ≫ γ =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          (CartesianMonoidalCategory.fst X X).left.appTop := by
    change _ ≫ ((Scheme.ΓSpecIso (CommRingCat.of (A ⊗[ULift.{u} ℤ] A))).inv ≫
      e.hom.appTop) = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun k : (X ⊗ X).left ⟶ X.left =>
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ k.appTop)
        (pullbackSpecIso_hom_fst (ULift.{u} ℤ) A A)
  have hr :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : A →ₐ[ULift.{u} ℤ]
            A ⊗[ULift.{u} ℤ] A).toRingHom ≫ γ =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          (CartesianMonoidalCategory.snd X X).left.appTop := by
    change _ ≫ ((Scheme.ΓSpecIso (CommRingCat.of (A ⊗[ULift.{u} ℤ] A))).inv ≫
      e.hom.appTop) = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun k : (X ⊗ X).left ⟶ X.left =>
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ k.appTop)
        (pullbackSpecIso_hom_snd (ULift.{u} ℤ) A A)
  have heval {T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))}
      (g : T ⟶ X) :
      (HomOver.root n T g).val.val =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop)
          (generator.{u} n) := by
    rfl
  have hc : HomOver.root n (X ⊗ X) c =
      HomOver.root n (X ⊗ X) (CartesianMonoidalCategory.fst X X) *
        HomOver.root n (X ⊗ X) (CartesianMonoidalCategory.snd X X) := by
    apply rootsOfUnity.coe_injective
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ c.left.appTop)
        (generator.{u} n) =
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (CartesianMonoidalCategory.fst X X).left.appTop) (generator.{u} n)) *
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (CartesianMonoidalCategory.snd X X).left.appTop) (generator.{u} n))
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (e.hom ≫ Spec.map (CommRingCat.ofHom (CoordinateRing.comul.{u} n))).appTop)
        (generator.{u} n) = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
    change γ (CoordinateRing.comul.{u} n (generator.{u} n)) = _
    rw [CoordinateRing.comul_generator]
    change γ (generator.{u} n ⊗ₜ[ULift.{u} ℤ] generator.{u} n) = _
    have htmul :
        generator.{u} n ⊗ₜ[ULift.{u} ℤ] generator.{u} n =
          (Algebra.TensorProduct.includeLeft : A →ₐ[ULift.{u} ℤ]
            A ⊗[ULift.{u} ℤ] A) (generator.{u} n) *
          (Algebra.TensorProduct.includeRight : A →ₐ[ULift.{u} ℤ]
            A ⊗[ULift.{u} ℤ] A) (generator.{u} n) := by
      rw [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp
    rw [htmul, map_mul]
    change (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[ULift.{u} ℤ]
          A ⊗[ULift.{u} ℤ] A).toRingHom ≫ γ) (generator.{u} n) *
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[ULift.{u} ℤ]
          A ⊗[ULift.{u} ℤ] A).toRingHom ≫ γ) (generator.{u} n) = _
    rw [hl, hr]
  have hm : μ[X] = c := by
    apply (HomOver.equiv n (X ⊗ X)).injective
    change HomOver.root n (X ⊗ X) μ[X] = HomOver.root n (X ⊗ X) c
    rw [MonObj.mul_eq_mul, HomOver.root_mul, hc]
  exact congrArg (fun k : X ⊗ X ⟶ X => k.left) hm

/-- Base change of the integral roots-of-unity group scheme to a scheme `S`. -/
def baseChange (n : ℕ) [NeZero n] (S : Scheme.{u}) : CommGrp (Over S) :=
  (Over.pullback (specULiftZIsTerminal.from S)).mapCommGrp.obj (groupScheme.{u} n)

notation3:arg "μₙ " n:arg " over " S:arg =>
  AlgebraicGeometry.RootsOfUnity.baseChange n S
notation3:arg "μ₃" " over " S:arg =>
  AlgebraicGeometry.RootsOfUnity.baseChange 3 S

/-- The underlying object after base change is the canonical pullback of `overInt n`. -/
theorem baseChange_X (n : ℕ) [NeZero n] (S : Scheme.{u}) :
    (μₙ n over S).X =
      (Over.pullback (specULiftZIsTerminal.from S)).obj (μₙ n : CommGrp _).X := rfl

namespace BaseChange

/-- The pullback adjunction identifies base-changed points with integral points. -/
def pullbackHomEquiv (n : ℕ) [NeZero n] (S : Scheme.{u}) (T : Over S) :
    (T ⟶ (μₙ n over S).X) ≃
      ((Over.map (specULiftZIsTerminal.from S)).obj T ⟶ (μₙ n : CommGrp _).X) :=
  (Over.mapPullbackAdj (specULiftZIsTerminal.from S)).homEquiv
    T (μₙ n : CommGrp _).X |>.symm

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback-adjunction equivalence preserves multiplication of points. -/
theorem pullbackHomEquiv_map_mul (n : ℕ) [NeZero n] (S : Scheme.{u}) (T : Over S)
    (f g : T ⟶ (μₙ n over S).X) :
    pullbackHomEquiv n S T (f * g) =
      pullbackHomEquiv n S T f * pullbackHomEquiv n S T g := by
  let q := specULiftZIsTerminal.from S
  have hp (k : T ⟶ (μₙ n over S).X) :
      (pullbackHomEquiv n S T k).left = k.left ≫ pullback.fst _ _ := by
    simp only [pullbackHomEquiv, Over.mapPullbackAdj,
      Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  apply Over.OverMorphism.ext
  rw [hp]
  change ((CartesianMonoidalCategory.lift f g).left ≫
      ((Functor.LaxMonoidal.μ (Over.pullback q) (overInt.{u} n) (overInt.{u} n)).left ≫
        ((Over.pullback q).map μ[overInt.{u} n]).left)) ≫ pullback.fst _ _ =
    (CartesianMonoidalCategory.lift (pullbackHomEquiv n S T f)
      (pullbackHomEquiv n S T g)).left ≫ μ[overInt.{u} n].left
  simp only [Over.pullback_map_left]
  erw [Category.assoc, Category.assoc, pullback.lift_fst]
  have hproj :
      (CartesianMonoidalCategory.lift f g).left ≫
          (Functor.LaxMonoidal.μ (Over.pullback q) (overInt.{u} n) (overInt.{u} n)).left ≫
            pullback.fst (overInt.{u} n ⊗ overInt.{u} n).hom q =
        (CartesianMonoidalCategory.lift (pullbackHomEquiv n S T f)
          (pullbackHomEquiv n S T g)).left := by
    apply pullback.hom_ext
    · simp only [Over.lift_left, hp]
      erw [Category.assoc, Category.assoc,
        Over.μ_pullback_left_fst_fst (f := q) (overInt.{u} n) (overInt.{u} n),
        pullback.lift_fst_assoc, pullback.lift_fst]
      rfl
    · simp only [Over.lift_left, hp]
      erw [Category.assoc, Category.assoc,
        Over.μ_pullback_left_fst_snd (f := q) (overInt.{u} n) (overInt.{u} n),
        pullback.lift_snd_assoc, pullback.lift_snd]
      rfl
  simpa only [Category.assoc] using
    congrArg (fun k => k ≫ μ[overInt.{u} n].left) hproj

/-- The multiplicative point equivalence supplied by the pullback adjunction. -/
def pullbackHomMulEquiv (n : ℕ) [NeZero n] (S : Scheme.{u}) (T : Over S) :
    (T ⟶ (μₙ n over S).X) ≃*
      ((Over.map (specULiftZIsTerminal.from S)).obj T ⟶ (μₙ n : CommGrp _).X) where
  toEquiv := pullbackHomEquiv n S T
  map_mul' := pullbackHomEquiv_map_mul n S T

/-- Points of the base-changed group scheme are roots of unity in global sections. -/
def homMulEquiv (n : ℕ) [NeZero n] (S : Scheme.{u}) (T : Over S) :
    (T ⟶ (μₙ n over S).X) ≃* rootsOfUnity n Γ(T.left, ⊤) :=
  (pullbackHomMulEquiv n S T).trans
    (HomOver.mulEquiv n ((Over.map (specULiftZIsTerminal.from S)).obj T))

/-- The base-changed point equivalence first projects to the integral model. -/
theorem homMulEquiv_apply (n : ℕ) [NeZero n] (S : Scheme.{u}) (T : Over S)
    (f : T ⟶ (μₙ n over S).X) :
    homMulEquiv n S T f =
      HomOver.mulEquiv n ((Over.map (specULiftZIsTerminal.from S)).obj T)
        (pullbackHomEquiv n S T f) := rfl

/-- The base-changed point equivalence is natural under precomposition over the base. -/
theorem homMulEquiv_naturality (n : ℕ) [NeZero n] (S : Scheme.{u})
    {T T' : Over S} (g : T' ⟶ T) (f : T ⟶ (μₙ n over S).X) :
    homMulEquiv n S T' (g ≫ f) =
      restrictRootsOfUnity (Scheme.Γ.map g.left.op).hom n (homMulEquiv n S T f) := by
  let q := specULiftZIsTerminal.from S
  change HomOver.mulEquiv n ((Over.map q).obj T')
      (((Over.mapPullbackAdj q).homEquiv T' (μₙ n : CommGrp _).X).symm (g ≫ f)) =
    restrictRootsOfUnity (Scheme.Γ.map g.left.op).hom n
      (HomOver.mulEquiv n ((Over.map q).obj T)
        (((Over.mapPullbackAdj q).homEquiv T (μₙ n : CommGrp _).X).symm f))
  rw [Adjunction.homEquiv_naturality_left_symm]
  exact HomOver.mulEquiv_naturality n ((Over.map q).map g)
    (pullbackHomEquiv n S T f)

/-- The roots-of-unity functor over `S` is represented by the base-changed affine scheme. -/
def representableBy (n : ℕ) [NeZero n] (S : Scheme.{u}) :
    (functorOfPoints S n ⋙ forget CommGrpCat).RepresentableBy (μₙ n over S).X where
  homEquiv := (homMulEquiv n S _).toEquiv
  homEquiv_comp := by
    intro T T' f g
    change homMulEquiv n S T (f ≫ g) =
      restrictRootsOfUnity (Scheme.Γ.map f.left.op).hom n (homMulEquiv n S T' g)
    exact homMulEquiv_naturality n S f g

/-- The representing equivalence after base change is the multiplicative point equivalence. -/
theorem representableBy_homEquiv (n : ℕ) [NeZero n] (S : Scheme.{u}) (T : Over S) :
    (representableBy n S).homEquiv = (homMulEquiv n S T).toEquiv := rfl

end BaseChange
end AlgebraicGeometry.RootsOfUnity
