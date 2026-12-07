module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace ValuativeCriterion.Existence

/-- For a representable morphism of algebraic spaces, the existence criterion
allowing dominating extensions is equivalent to the existence of lifts over
every original valuative square. -/
theorem iff_hasLift {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    Existence f ↔ ∀ sq : ValuativeCommSq f, sq.commSq.HasLift :=
  sorry

/-- Lifts in every valuative square imply the existence criterion allowing
dominating extensions. -/
theorem of_hasLift {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (h : ∀ sq : ValuativeCommSq f, sq.commSq.HasLift) : Existence f := by
  constructor
  intro sq
  obtain ⟨l⟩ := (h sq).exists_lift
  let liftHom :
      ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.R)) ≫
        sq.structureHom)) ⟶ X :=
    ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.R))) rfl ≫ l.l
  have fac_left :
      ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))) rfl ≫ liftHom =
        ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.K sq.K)))
          (ValuativeCommSq.Extension.specK_compat_of sq sq.R sq.K) ≫ sq.i₁ := by
    have hcomp :
        ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))) rfl ≫
            ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.R))) rfl =
          ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.K sq.K)))
            (ValuativeCommSq.Extension.specK_compat_of sq sq.R sq.K) ≫ sq.verticalMap := by
      change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      apply Over.OverMorphism.ext
      simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
        Over.comp_left, Over.homMk_left]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    dsimp only [liftHom]
    calc
      _ = (_ ≫ _) ≫ l.l := (Category.assoc _ _ _).symm
      _ = (_ ≫ sq.verticalMap) ≫ l.l := congrArg (fun a ↦ a ≫ l.l) hcomp
      _ = _ ≫ (sq.verticalMap ≫ l.l) := Category.assoc _ _ _
      _ = _ := congrArg (fun a ↦ ofOverHomMk
        (Spec.map (CommRingCat.ofHom (algebraMap sq.K sq.K)))
        (ValuativeCommSq.Extension.specK_compat_of sq sq.R sq.K) ≫ a) l.fac_left
  have fac_right :
      liftHom ≫ f =
        ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.R))) rfl ≫ sq.i₂ := by
    dsimp only [liftHom]
    rw [Category.assoc, l.fac_right]
  exact ⟨ValuativeCommSq.Extension.of sq sq.R sq.K liftHom fac_left fac_right⟩

/-- For a representable morphism satisfying the existence criterion, every
valuative square admits a lift over its original valuation ring. -/
theorem hasLift {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) [Existence f]
    (sq : ValuativeCommSq f) : sq.commSq.HasLift :=
  (iff_hasLift hf).mp inferInstance sq

/-- For a morphism of schemes over `S`, the scheme existence criterion agrees
with the algebraic-space criterion after the canonical `ofOver` embedding.
In particular, allowing dominating valuation-ring extensions adds no freedom
for morphisms of schemes. -/
theorem ofOver_iff {S : Scheme.{u}} {T T' : Over S} (g : T ⟶ T') :
    AlgebraicGeometry.ValuativeCriterion.Existence g.left ↔
      Existence ((ofOverFunctor S).map g) :=
  sorry

end ValuativeCriterion.Existence

namespace ValuativeCriterion.Uniqueness

/-- The scheme and algebraic-space uniqueness criteria agree under the
canonical `ofOver` embedding; neither criterion extends the fraction field. -/
theorem ofOver_iff {S : Scheme.{u}} {T T' : Over S} (g : T ⟶ T') :
    AlgebraicGeometry.ValuativeCriterion.Uniqueness g.left ↔
      Uniqueness ((ofOverFunctor S).map g) :=
  sorry

end ValuativeCriterion.Uniqueness
end AlgebraicGeometry.AlgebraicSpace
