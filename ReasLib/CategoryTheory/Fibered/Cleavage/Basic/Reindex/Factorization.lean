module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Lift
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Ext
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through chosen cartesian arrows

This leaf owns the universal factor through a cleavage's chosen cartesian arrow and its
specialization to the vertical-cartesian factorization of an arbitrary total-category morphism.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

open Functor Fiber

namespace Functor.Cleavage

set_option backward.isDefEq.respectTransparency false

variable {p : S ⥤ C}

/-- The canonical factor of an ambient morphism through the cartesian arrow selected by a
cleavage. The input morphism lies over `g ≫ f`, and the factor lies over `g`. -/
noncomputable def cartesianFactor (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} (phi : y ⟶ x.1) [p.IsHomLift (g ≫ f) phi] :
    y ⟶ (chi.reindexObj f x).1 :=
  @IsStronglyCartesian.map C S _ _ p V U (chi.reindexObj f x).1 x.1
    f (chi.cartesianHom f x) (chi.reindexLift f x).isStronglyCartesian
    W y g (g ≫ f) rfl phi inferInstance

/-- The canonical factor through a selected cartesian arrow lies over the remaining base arrow. -/
theorem cartesianFactor.isHomLift (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} (phi : y ⟶ x.1) [p.IsHomLift (g ≫ f) phi] :
    p.IsHomLift g (chi.cartesianFactor f g x phi) := by
  letI : p.IsStronglyCartesian f (chi.cartesianHom f x) :=
    (chi.reindexLift f x).isStronglyCartesian
  exact IsStronglyCartesian.map_isHomLift p f (chi.cartesianHom f x) rfl phi

/-- The canonical factor through a selected cartesian arrow has the prescribed composite. -/
@[simp, reassoc]
theorem cartesianFactor.fac (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} (phi : y ⟶ x.1) [p.IsHomLift (g ≫ f) phi] :
    chi.cartesianFactor f g x phi ≫ chi.cartesianHom f x = phi := by
  letI : p.IsStronglyCartesian f (chi.cartesianHom f x) :=
    (chi.reindexLift f x).isStronglyCartesian
  exact IsStronglyCartesian.fac p f (chi.cartesianHom f x) rfl phi

/-- A factor with the correct base arrow and composite is the canonical factor through the
selected cartesian arrow. -/
theorem cartesianFactor.unique (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} (phi : y ⟶ x.1) [p.IsHomLift (g ≫ f) phi]
    (psi : y ⟶ (chi.reindexObj f x).1) [p.IsHomLift g psi]
    (hpsi : psi ≫ chi.cartesianHom f x = phi) :
    psi = chi.cartesianFactor f g x phi := by
  letI : p.IsStronglyCartesian f (chi.cartesianHom f x) :=
    (chi.reindexLift f x).isStronglyCartesian
  exact IsStronglyCartesian.map_uniq p f (chi.cartesianHom f x) rfl phi psi hpsi

/-- The selected cartesian arrow is right-cancellative among ambient arrows lying over the same
base arrow. -/
theorem cartesianHom.hom_ext (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} {phi psi : y ⟶ (chi.reindexObj f x).1}
    [p.IsHomLift g phi] [p.IsHomLift g psi]
    (h : phi ≫ chi.cartesianHom f x = psi ≫ chi.cartesianHom f x) :
    phi = psi := by
  letI : p.IsStronglyCartesian f (chi.cartesianHom f x) :=
    (chi.reindexLift f x).isStronglyCartesian
  exact IsStronglyCartesian.ext p f (chi.cartesianHom f x) g h

/-- Universal-property form of `cartesianFactor`: factors through the selected cartesian arrow
exist uniquely among arrows over the prescribed remaining base arrow. -/
theorem cartesianFactor.existsUnique (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} (phi : y ⟶ x.1) [p.IsHomLift (g ≫ f) phi] :
    ∃! psi : y ⟶ (chi.reindexObj f x).1,
      p.IsHomLift g psi ∧ psi ≫ chi.cartesianHom f x = phi := by
  refine ⟨chi.cartesianFactor f g x phi,
    ⟨cartesianFactor.isHomLift chi f g x phi, cartesianFactor.fac chi f g x phi⟩, ?_⟩
  intro psi hpsi
  letI := hpsi.1
  exact cartesianFactor.unique chi f g x phi psi hpsi.2

/-- The reindexing target attached to an ambient morphism: the codomain is reindexed along
its image in the base. This is the data owner for vertical-cartesian factorizations. -/
@[stacks 02XN]
def reindexTarget (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) : Fiber p (p.obj x) :=
  chi.reindexObj (p.map phi)
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y))

/-- The ambient vertical factor of a morphism through the cartesian arrow selected by a
cleavage. -/
noncomputable def verticalFactorHom (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    x ⟶ (chi.reindexTarget phi).1 :=
  @cartesianFactor C _ S _ p chi (p.obj y) (p.obj x) (p.obj x)
    (p.map phi) (𝟙 (p.obj x))
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) x phi
    (IsHomLift.lift_id_comp p (p.map phi) phi)

/-- The ambient vertical factor lies over the identity of the source base object. -/
theorem verticalFactorHom.isHomLift (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    p.IsHomLift (𝟙 (p.obj x)) (chi.verticalFactorHom phi) := by
  letI : p.IsHomLift (𝟙 (p.obj x) ≫ p.map phi) phi :=
    IsHomLift.lift_id_comp p (p.map phi) phi
  exact cartesianFactor.isHomLift chi (p.map phi) (𝟙 (p.obj x))
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) phi

/-- The vertical factor of an ambient morphism, bundled in the source fiber. -/
@[stacks 02XN]
noncomputable def verticalFactor (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    (Fiber.mk (p := p) (a := x) rfl : Fiber p (p.obj x)) ⟶ chi.reindexTarget phi :=
  ⟨chi.verticalFactorHom phi, verticalFactorHom.isHomLift chi phi⟩

/-- The underlying total-category arrow of the bundled vertical factor is `verticalFactorHom`. -/
@[simp]
theorem verticalFactor.val (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    (chi.verticalFactor phi).1 = chi.verticalFactorHom phi := rfl

/-- The vertical factor followed by the selected cartesian arrow is the original ambient
morphism. -/
@[simp, reassoc, stacks 02XN]
theorem verticalFactor.fac (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    (chi.verticalFactor phi).1 ≫
        chi.cartesianHom (p.map phi)
          (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) =
      phi := by
  letI : p.IsHomLift (𝟙 (p.obj x) ≫ p.map phi) phi :=
    IsHomLift.lift_id_comp p (p.map phi) phi
  exact cartesianFactor.fac chi (p.map phi) (𝟙 (p.obj x))
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) phi

/-- A vertical morphism with the prescribed cartesian factorization is the canonical vertical
factor. -/
theorem verticalFactor.unique (chi : p.Cleavage) {x y : S} (phi : x ⟶ y)
    (psi : (Fiber.mk (p := p) (a := x) rfl : Fiber p (p.obj x)) ⟶
      chi.reindexTarget phi)
    (hpsi : psi.1 ≫ chi.cartesianHom (p.map phi)
      (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) = phi) :
    psi = chi.verticalFactor phi := by
  apply Subtype.ext
  letI : p.IsHomLift (𝟙 (p.obj x) ≫ p.map phi) phi :=
    IsHomLift.lift_id_comp p (p.map phi) phi
  letI : p.IsHomLift (𝟙 (p.obj x)) psi.1 := psi.2
  exact cartesianFactor.unique chi (p.map phi) (𝟙 (p.obj x))
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) phi psi.1 hpsi

/-- Universal-property form of the bundled vertical factorization. -/
theorem verticalFactor.existsUnique (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    ∃! psi : (Fiber.mk (p := p) (a := x) rfl : Fiber p (p.obj x)) ⟶
        chi.reindexTarget phi,
      psi.1 ≫ chi.cartesianHom (p.map phi)
        (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) = phi := by
  exact ⟨chi.verticalFactor phi, verticalFactor.fac chi phi,
    fun psi hpsi ↦ verticalFactor.unique chi phi psi hpsi⟩

/-- If an ambient morphism is strongly cartesian over its image in the base, its vertical
factor is an isomorphism in the source fiber. -/
theorem verticalFactor.isIso_of_isStronglyCartesian
    (chi : p.Cleavage) {x y : S} (phi : x ⟶ y)
    [p.IsStronglyCartesian (p.map phi) phi] :
    IsIso (chi.verticalFactor phi) := by
  let z := (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y))
  let c := chi.cartesianHom (p.map phi) z
  letI : p.IsStronglyCartesian (p.map phi) c := (chi.reindexLift (p.map phi) z).isStronglyCartesian
  let ψ := IsStronglyCartesian.map p (p.map phi) phi (Category.id_comp (p.map phi)).symm c
  let ψf : chi.reindexTarget phi ⟶ (Fiber.mk (p := p) (a := x) rfl : Fiber p (p.obj x)) :=
    ⟨ψ, inferInstance⟩
  letI : p.IsHomLift (𝟙 (p.obj x)) (chi.verticalFactor phi).1 :=
    (chi.verticalFactor phi).2
  letI : p.IsHomLift (𝟙 (p.obj x)) ψ := ψf.2
  letI : p.IsHomLift (𝟙 (p.obj x)) (𝟙 x) := IsHomLift.id rfl
  letI : p.IsHomLift (𝟙 (p.obj x)) (𝟙 (chi.reindexTarget phi).1) :=
    IsHomLift.id (chi.reindexTarget phi).2
  letI : p.IsHomLift (𝟙 (p.obj x)) ((chi.verticalFactor phi).1 ≫ ψ) :=
    (chi.verticalFactor phi ≫ ψf).2
  letI : p.IsHomLift (𝟙 (p.obj x)) (ψ ≫ (chi.verticalFactor phi).1) :=
    (ψf ≫ chi.verticalFactor phi).2
  have hψ : ψ ≫ phi = c := IsStronglyCartesian.fac p (p.map phi) phi _ c
  have hfac : (chi.verticalFactor phi).1 ≫ c = phi := verticalFactor.fac chi phi
  refine ⟨⟨ψf, ?_, ?_⟩⟩
  · apply Subtype.ext
    change (chi.verticalFactor phi).1 ≫ ψ = 𝟙 x
    apply IsStronglyCartesian.ext p (p.map phi) phi (𝟙 (p.obj x))
    calc
      ((chi.verticalFactor phi).1 ≫ ψ) ≫ phi =
          (chi.verticalFactor phi).1 ≫ (ψ ≫ phi) := Category.assoc _ _ _
      _ = (chi.verticalFactor phi).1 ≫ c := congrArg ((chi.verticalFactor phi).1 ≫ ·) hψ
      _ = phi := hfac
      _ = 𝟙 x ≫ phi := (Category.id_comp phi).symm
  · apply Subtype.ext
    change ψ ≫ (chi.verticalFactor phi).1 = 𝟙 (chi.reindexTarget phi).1
    apply IsStronglyCartesian.ext p (p.map phi) c (𝟙 (p.obj x))
    calc
      (ψ ≫ (chi.verticalFactor phi).1) ≫ c =
          ψ ≫ ((chi.verticalFactor phi).1 ≫ c) := Category.assoc _ _ _
      _ = ψ ≫ phi := congrArg (ψ ≫ ·) hfac
      _ = c := hψ
      _ = 𝟙 (chi.reindexTarget phi).1 ≫ c := (Category.id_comp c).symm

/-- An ambient morphism whose vertical factor is invertible is strongly cartesian over its
image in the base. -/
theorem verticalFactor.isStronglyCartesian_of_isIso
    (chi : p.Cleavage) {x y : S} (phi : x ⟶ y)
    [IsIso (chi.verticalFactor phi)] :
    p.IsStronglyCartesian (p.map phi) phi := by
  let z := (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y))
  letI : p.IsHomLift (𝟙 (p.obj x)) (chi.verticalFactor phi).1 :=
    (chi.verticalFactor phi).2
  haveI : IsIso (chi.verticalFactor phi).1 := by
    change IsIso (Fiber.fiberInclusion.map (chi.verticalFactor phi))
    infer_instance
  letI : p.IsStronglyCartesian (𝟙 (p.obj x)) (chi.verticalFactor phi).1 := inferInstance
  letI : p.IsStronglyCartesian (p.map phi) (chi.cartesianHom (p.map phi) z) :=
    (chi.reindexLift (p.map phi) z).isStronglyCartesian
  have h : p.IsStronglyCartesian (𝟙 (p.obj x) ≫ p.map phi)
      ((chi.verticalFactor phi).1 ≫ chi.cartesianHom (p.map phi) z) := inferInstance
  have hfac : (chi.verticalFactor phi).1 ≫ chi.cartesianHom (p.map phi) z = phi :=
    verticalFactor.fac chi phi
  rw [Category.id_comp] at h
  exact Eq.mp (congrArg (fun k : x ⟶ y => p.IsStronglyCartesian (p.map phi) k) hfac) h

/-- Strong cartesianness over the image in the base is detected by the vertical factor. -/
theorem verticalFactor.isIso_iff_isStronglyCartesian
    (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    IsIso (chi.verticalFactor phi) ↔ p.IsStronglyCartesian (p.map phi) phi := by
  constructor
  · intro h
    letI := h
    exact verticalFactor.isStronglyCartesian_of_isIso chi phi
  · intro h
    letI := h
    exact verticalFactor.isIso_of_isStronglyCartesian chi phi

/-- Morphisms into a chosen reindexing object are determined by their composites with the chosen
strongly cartesian arrow. -/
theorem cartesianHom.ext (chi : p.Cleavage) {U V : C} (f : V ⟶ U)
    {x : Fiber p U} {y : Fiber p V} {phi psi : y ⟶ chi.reindexObj f x}
    (h : phi.1 ≫ chi.cartesianHom f x = psi.1 ≫ chi.cartesianHom f x) :
    phi = psi := by
  apply Subtype.ext
  letI : p.IsHomLift (𝟙 V) phi.1 := phi.2
  letI : p.IsHomLift (𝟙 V) psi.1 := psi.2
  exact cartesianHom.hom_ext chi f (𝟙 V) x h

/-- Composing the chosen cartesian arrow with a morphism in the target fiber remains a lift of
the original base arrow. -/
theorem cartesianHom.comp.isHomLift (chi : p.Cleavage) {U V : C} (f : V ⟶ U)
    {x y : Fiber p U} (phi : x ⟶ y) :
    p.IsHomLift f (chi.cartesianHom f x ≫ phi.1) := by
  letI : p.IsStronglyCartesian f (chi.cartesianHom f x) :=
    cartesianHom.isStronglyCartesian chi f x
  letI : p.IsHomLift (𝟙 U) phi.1 := phi.2
  infer_instance

end Functor.Cleavage

end CategoryTheory
