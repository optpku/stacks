module

public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Composition
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity comparisons for cleavage reindexing

This leaf owns the canonical identity comparison, its objectwise calculation rules, and the
section criterion for faithful reindexing.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {p : S ⥤ C} (χ : p.Cleavage)

/-- The ambient-domain comparison underlying the identity reindexing component.

It is the canonical `DomainIso.ofBaseIso` comparison between the chosen lift over `𝟙 U` and the
identity lift, with the base isomorphism specialized to `Iso.refl U`. -/
noncomputable abbrev Reindex.idAmbientIso
    (U : C) (x : Fiber p U) :
    x.1 ≅ ((𝟙 U)⁎[χ] x).1 :=
  IsStronglyCartesian.DomainIso.ofBaseIso (g := Iso.refl U) p
    (Category.id_comp (𝟙 U)).symm
    (χ.cartesianHom (𝟙 U) x) (𝟙 (x.1))
    (cartesianHom.isStronglyCartesian χ (𝟙 U) x)
    (Functor.IsHomLift.isStronglyCartesian_of_isIso
      (p := p) (f := 𝟙 U) (φ := 𝟙 (x.1)) (𝟙 x : x ⟶ x).2)

/-- The forward ambient identity comparison lies over `𝟙 U`. -/
theorem Reindex.idAmbientIso.hom.isHomLift
    (U : C) (x : Fiber p U) :
    p.IsHomLift (𝟙 U) (Reindex.idAmbientIso χ U x).hom := by
  letI : p.IsStronglyCartesian (𝟙 U) (χ.cartesianHom (𝟙 U) x) :=
    (χ.reindexLift (𝟙 U) x).isStronglyCartesian
  letI : p.IsHomLift (𝟙 U) (𝟙 x.1) := (𝟙 x : x ⟶ x).2
  dsimp [Reindex.idAmbientIso, IsStronglyCartesian.DomainIso.ofBaseIso]
  infer_instance

/-- The inverse ambient identity comparison lies over `𝟙 U`. -/
theorem Reindex.idAmbientIso.inv.isHomLift
    (U : C) (x : Fiber p U) :
    p.IsHomLift (𝟙 U) (Reindex.idAmbientIso χ U x).inv := by
  letI : p.IsStronglyCartesian (𝟙 U) (χ.cartesianHom (𝟙 U) x) :=
    (χ.reindexLift (𝟙 U) x).isStronglyCartesian
  letI : p.IsHomLift (𝟙 U) (𝟙 x.1) := (𝟙 x : x ⟶ x).2
  dsimp [Reindex.idAmbientIso, IsStronglyCartesian.DomainIso.ofBaseIso]
  infer_instance

/-- The component at `x` of the unit comparison `𝟭 ≅ (𝟙 U)⁎[χ]`. -/
noncomputable def Reindex.idIsoApp
    (U : C) (x : Fiber p U) :
    x ≅ (𝟙 U)⁎[χ] x :=
  { hom :=
      ⟨(Reindex.idAmbientIso χ U x).hom,
        Reindex.idAmbientIso.hom.isHomLift χ U x⟩
    inv :=
      ⟨(Reindex.idAmbientIso χ U x).inv,
        Reindex.idAmbientIso.inv.isHomLift χ U x⟩
    hom_inv_id := Fiber.hom_ext (Reindex.idAmbientIso χ U x).hom_inv_id
    inv_hom_id := Fiber.hom_ext (Reindex.idAmbientIso χ U x).inv_hom_id }

/-- The forward unit-comparison component factors the chosen identity pullback arrow through
the identity of `x`. -/
@[reassoc]
theorem Reindex.idIsoApp.hom.fac
    (U : C) (x : Fiber p U) :
    (Reindex.idIsoApp χ U x).hom.1 ≫ χ.cartesianHom (𝟙 U) x =
      𝟙 (x.1) := by
  letI : p.IsStronglyCartesian (𝟙 U) (χ.cartesianHom (𝟙 U) x) :=
    (χ.reindexLift (𝟙 U) x).isStronglyCartesian
  letI : p.IsHomLift (𝟙 U) (𝟙 x.1) := (𝟙 x : x ⟶ x).2
  dsimp [Reindex.idIsoApp, Reindex.idAmbientIso,
    IsStronglyCartesian.DomainIso.ofBaseIso, IsStronglyCartesian.domainIsoOfBaseIso]
  exact IsStronglyCartesian.fac _ _ _ _ _
/- Proof strategy: unfold `Reindex.idIsoApp` and apply `IsCartesian.fac` to the
domain-uniqueness isomorphism between the identity and chosen cartesian arrows. -/

/-- The inverse unit-comparison component is the chosen pullback arrow along the identity. -/
@[simp, reassoc]
theorem Reindex.idIsoApp.inv.eq_cartesianHom
    (U : C) (x : Fiber p U) :
    (Reindex.idIsoApp χ U x).inv.1 = χ.cartesianHom (𝟙 U) x := by
  let e := Reindex.idAmbientIso χ U x
  have h : e.hom ≫ χ.cartesianHom (𝟙 U) x = 𝟙 x.1 :=
    Reindex.idIsoApp.hom.fac χ U x
  calc
    e.inv = e.inv ≫ (e.hom ≫ χ.cartesianHom (𝟙 U) x) := by rw [h, Category.comp_id]
    _ = χ.cartesianHom (𝟙 U) x := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
/- Proof strategy: insert `Reindex.idIsoApp.hom.fac` and cancel the inverse-hom pair of
`Reindex.idIsoApp`. -/

/-- Naturality of the componentwise unit comparison. -/
theorem Reindex.idIsoApp.hom.naturality
    (U : C) {x y : Fiber p U} (φ : x ⟶ y) :
    φ ≫ (Reindex.idIsoApp χ U y).hom =
      (Reindex.idIsoApp χ U x).hom ≫ ((𝟙 U)⁎[χ]).map φ := by
  apply (cancel_mono (Reindex.idIsoApp χ U y).inv).1
  apply Fiber.hom_ext
  change (φ.1 ≫ (Reindex.idIsoApp χ U y).hom.1) ≫
      (Reindex.idIsoApp χ U y).inv.1 =
    ((Reindex.idIsoApp χ U x).hom.1 ≫ (((𝟙 U)⁎[χ]).map φ).1) ≫
      (Reindex.idIsoApp χ U y).inv.1
  rw [Reindex.idIsoApp.inv.eq_cartesianHom]
  simp only [Category.assoc, Reindex.idIsoApp.hom.fac, reindex.map_fac,
    Reindex.idIsoApp.hom.fac_assoc, Category.comp_id, Category.id_comp]
/- Proof strategy: forget to `S`, postcompose with the chosen cartesian arrow over `𝟙 U`,
and use `reindexMap.fac` plus `Reindex.idIsoApp.hom.fac`; cartesian uniqueness finishes. -/

/-- Inverse naturality of the componentwise unit comparison. -/
theorem Reindex.idIsoApp.inv.naturality
    (U : C) {x y : Fiber p U} (φ : x ⟶ y) :
    ((𝟙 U)⁎[χ]).map φ ≫ (Reindex.idIsoApp χ U y).inv =
      (Reindex.idIsoApp χ U x).inv ≫ φ := by
  exact (NatIso.ofComponents (F := 𝟭 (Fiber p U)) (G := (𝟙 U)⁎[χ])
    (Reindex.idIsoApp χ U)
    (fun ψ ↦ Reindex.idIsoApp.hom.naturality χ U ψ)).inv.naturality φ

/-- Conjugating a fiber morphism by the unit comparison gives its reindexing along the
identity. -/
@[reassoc]
theorem Reindex.idIsoApp.conjugation.toReindex
    (U : C) {x y : Fiber p U} (φ : x ⟶ y) :
    (Reindex.idIsoApp χ U x).inv ≫ φ ≫
        (Reindex.idIsoApp χ U y).hom =
      ((𝟙 U)⁎[χ]).map φ := by
  exact NatIso.naturality_1
    (NatIso.ofComponents (F := 𝟭 (Fiber p U)) (G := (𝟙 U)⁎[χ])
      (Reindex.idIsoApp χ U)
      (fun ψ ↦ Reindex.idIsoApp.hom.naturality χ U ψ)) φ

/-- Conjugating identity reindexing by the unit comparison recovers the original fiber
morphism. -/
@[reassoc]
theorem Reindex.idIsoApp.conjugation.toIdentity
    (U : C) {x y : Fiber p U} (φ : x ⟶ y) :
    (Reindex.idIsoApp χ U x).hom ≫ ((𝟙 U)⁎[χ]).map φ ≫
        (Reindex.idIsoApp χ U y).inv =
      φ := by
  exact NatIso.naturality_2
    (NatIso.ofComponents (F := 𝟭 (Fiber p U)) (G := (𝟙 U)⁎[χ])
      (Reindex.idIsoApp χ U)
      (fun ψ ↦ Reindex.idIsoApp.hom.naturality χ U ψ)) φ

/-- The canonical unit comparison `α_U : 𝟭 (Fiber p U) ≅ (𝟙 U)⁎[χ]`. -/
@[stacks 02XN, stacks 02XO "(2)"]
noncomputable def Reindex.idIso
    (U : C) :
    𝟭 (Fiber p U) ≅ (𝟙 U)⁎[χ] :=
  NatIso.ofComponents (Reindex.idIsoApp χ U)
    (fun φ ↦ Reindex.idIsoApp.hom.naturality χ U φ)

/-- The forward component of the bundled unit comparison is its named objectwise
comparison. -/
@[simp]
theorem Reindex.idIso.hom.app
    (U : C) (x : Fiber p U) :
    (Reindex.idIso χ U).hom.app x = (Reindex.idIsoApp χ U x).hom := rfl

/-- The inverse component of the bundled unit comparison is its named objectwise
comparison. -/
@[simp]
theorem Reindex.idIso.inv.app
    (U : C) (x : Fiber p U) :
    (Reindex.idIso χ U).inv.app x = (Reindex.idIsoApp χ U x).inv := rfl

/-- The unit comparison is uniquely characterized by its identity-pullback factorization. -/
theorem Reindex.idIso.unique
    (U : C) (α : 𝟭 (Fiber p U) ≅ (𝟙 U)⁎[χ])
    (hα : ∀ x : Fiber p U,
      (α.hom.app x).1 ≫ χ.cartesianHom (𝟙 U) x = 𝟙 (x.1)) :
    α = Reindex.idIso χ U := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply cartesianHom.ext χ (𝟙 U)
  exact (hα x).trans (Reindex.idIsoApp.hom.fac χ U x).symm
/- Proof strategy: ext objectwise and apply cartesian uniqueness after forgetting to `S`;
`hα` and `Reindex.idIsoApp.hom.fac` give the same postcomposition. -/

/-- Reindexing along a base morphism with a section is faithful. The chosen lifts over `s` and
`f` compose to a strongly cartesian arrow over an identity, so the lift over `f` is epi. -/
theorem Reindex.faithfulOfSection
    {U V : C} (f : V ⟶ U) (s : U ⟶ V) (hs : s ≫ f = 𝟙 U) :
    Functor.Faithful (χ.reindex f) := by
  constructor
  intro x y φ ψ h
  let c := χ.cartesianHom f x
  let d := χ.cartesianHom s (χ.reindexObj f x)
  letI : p.IsStronglyCartesian f c := (χ.reindexLift f x).isStronglyCartesian
  letI : p.IsStronglyCartesian s d := (χ.reindexLift s (χ.reindexObj f x)).isStronglyCartesian
  letI : IsIso (s ≫ f) := by rw [hs]; infer_instance
  letI : p.IsStronglyCartesian (s ≫ f) (d ≫ c) := inferInstance
  letI : IsIso (d ≫ c) := IsStronglyCartesian.isIso_of_base_isIso p (s ≫ f) (d ≫ c)
  letI : Epi c := epi_of_epi d c
  apply Subtype.ext
  apply (cancel_epi c).1
  have hm : ((χ.reindex f).map φ).1 = ((χ.reindex f).map ψ).1 := congrArg Subtype.val h
  calc
    c ≫ φ.1 = ((χ.reindex f).map φ).1 ≫ χ.cartesianHom f y := (reindex.map_fac χ f φ).symm
    _ = ((χ.reindex f).map ψ).1 ≫ χ.cartesianHom f y :=
      congrArg (· ≫ χ.cartesianHom f y) hm
    _ = c ≫ ψ.1 := reindex.map_fac χ f ψ

end Functor.Cleavage

end CategoryTheory
