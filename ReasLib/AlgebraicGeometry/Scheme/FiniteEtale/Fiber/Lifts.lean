module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Basic
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The set-valued finite étale fiber is the actual functor of lifts of the
field-valued point, expressed in the slice category. -/
def finiteEtaleFiberType (s : Spec (.of Ω) ⟶ X) : FiniteEtale X ⥤ Type u :=
  MorphismProperty.Over.forget finiteEtaleMorphism ⊤ X ⋙ coyoneda.obj (op (Over.mk s))

set_option backward.isDefEq.respectTransparency false in
/-- A finite étale scheme has a finite fiber at a field-valued point. -/
instance finiteEtaleFiberType_finite (s : Spec (.of Ω) ⟶ X) (V : FiniteEtale X) :
    Finite ((finiteEtaleFiberType s).obj V) := by
  letI : IsFinite V.hom := V.prop.1
  let P := pullback V.hom s
  let g : P ⟶ Spec (.of Ω) := pullback.snd V.hom s
  let R : CommRingCat := Γ(Spec (.of Ω), ⊤)
  let A : CommRingCat := Γ(P, ⊤)
  letI : Algebra R A := g.appTop.hom.toAlgebra
  letI : Algebra R Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom.toAlgebra
  letI : Module.Finite R A := (RingHom.finite_algebraMap).mp g.finite_appTop
  -- Lifts give sections of the actual pullback, hence algebra maps to Ω.
  let lift (t : Over.mk s ⟶ Over.mk V.hom) : Spec (.of Ω) ⟶ P :=
    pullback.lift t.left (𝟙 _) (by simpa using Over.w t)
  have lift_fac (t : Over.mk s ⟶ Over.mk V.hom) : lift t ≫ g = 𝟙 _ :=
    pullback.lift_snd _ _ _
  let E : (Over.mk s ⟶ Over.mk V.hom) → (A →ₐ[R] Ω) := fun t ↦
    { toRingHom := (Scheme.ΓSpecIso (.of Ω)).hom.hom.comp (lift t).appTop.hom
      commutes' := by
        intro r
        change (Scheme.ΓSpecIso (.of Ω)).hom ((lift t).appTop (g.appTop r)) =
          (Scheme.ΓSpecIso (.of Ω)).hom r
        congr 1
        exact ConcreteCategory.congr_hom
          (by simpa using congrArg Scheme.Hom.appTop (lift_fac t)) r }
  apply Finite.of_injective E
  intro a b hab
  have hlift : lift a = lift b := by
    apply ext_of_isAffine
    ext r
    exact (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.injective
      (AlgHom.congr_fun hab r)
  apply Over.OverMorphism.ext
  simpa [lift] using congrArg (fun l : Spec (.of Ω) ⟶ P ↦ l ≫ pullback.fst V.hom s) hlift

/-- The finite-set functor of actual lifts at any field-valued point. -/
def finiteEtaleLiftFiber (s : Spec (.of Ω) ⟶ X) : FiniteEtale X ⥤ FintypeCat.{u} :=
  ObjectProperty.lift Finite (finiteEtaleFiberType s) (finiteEtaleFiberType_finite s)

/-- The carrier is the set of morphisms over the base. -/
theorem finiteEtaleLiftFiber_obj (s : Spec (.of Ω) ⟶ X) (V : FiniteEtale X) :
    ((finiteEtaleLiftFiber s).obj V).obj = (Over.mk s ⟶ Over.mk V.hom) := rfl

/-- A morphism acts on lifts by postcomposition. -/
theorem finiteEtaleLiftFiber_map_left (s : Spec (.of Ω) ⟶ X)
    {V W : FiniteEtale X} (a : V ⟶ W) (t : (finiteEtaleLiftFiber s).obj V) :
    ((finiteEtaleLiftFiber s).map a t).left = t.left ≫ a.left := rfl

/-- Base change identifies geometric lifts through the actual slice
map/pullback adjunction, not through equality of the two fiber functors. -/
def finiteEtaleFiberBaseChangeEquiv (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (V : FiniteEtale Y) :
    (finiteEtaleFiberType s).obj ((finiteEtaleBaseChange f).obj V) ≃
      (finiteEtaleFiberType (s ≫ f)).obj V :=
  ((Over.mapPullbackAdj f).homEquiv (Over.mk s) (Over.mk V.hom)).symm

/-- The finite étale base-change comparison has the explicit adjunction
equivalence on each geometric fiber. -/
def finiteEtaleLiftFiberBaseChangeIso (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    finiteEtaleBaseChange f ⋙ finiteEtaleLiftFiber s ≅ finiteEtaleLiftFiber (s ≫ f) :=
  NatIso.ofComponents (fun V ↦
    { hom := FintypeCat.homMk (finiteEtaleFiberBaseChangeEquiv f s V)
      inv := FintypeCat.homMk (finiteEtaleFiberBaseChangeEquiv f s V).symm
      hom_inv_id := by
        ext x
        exact (finiteEtaleFiberBaseChangeEquiv f s V).symm_apply_apply x
      inv_hom_id := by
        ext x
        exact (finiteEtaleFiberBaseChangeEquiv f s V).apply_symm_apply x }) (by
    intro V W a
    ext x
    exact (Over.mapPullbackAdj f).homEquiv_naturality_right_symm x
      ((MorphismProperty.Over.forget finiteEtaleMorphism ⊤ Y).map a))

/-- The forward comparison is composition with the first pullback projection. -/
theorem finiteEtaleLiftFiberBaseChangeIso_hom_left
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (V : FiniteEtale Y)
    (a : (finiteEtaleLiftFiber s).obj ((finiteEtaleBaseChange f).obj V)) :
    ((finiteEtaleLiftFiberBaseChangeIso f s).hom.app V a).left =
      a.left ≫ pullback.fst V.hom f := rfl

/-- The inverse comparison is the specified pullback lift. -/
theorem finiteEtaleLiftFiberBaseChangeIso_inv_left
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (V : FiniteEtale Y)
    (a : (finiteEtaleLiftFiber (s ≫ f)).obj V) :
    ((finiteEtaleLiftFiberBaseChangeIso f s).inv.app V a).left =
      pullback.lift a.left s (Over.w a) := by
  change (((Over.mapPullbackAdj f).homEquiv (Over.mk s) (Over.mk V.hom)) a).left = _
  simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end AlgebraicGeometry.Scheme
