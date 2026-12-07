module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom

/-! # Evaluation of morphisms between represented groupoid fibrations -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver
open FiberedCategoryOver.Groupoids

noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.toGroupoids
variable {S : Scheme.{u}}

/-- On objects, a presented `1`-morphism agrees with the canonical `1`-morphism associated to
its recovered algebraic-space map. -/
theorem evalMap_obj_eq {F G : AlgebraicSpace S}
    (ψ : F.toGroupoids ⟶ G.toGroupoids) :
    ∀ x, ψ.hom.obj x = (map (eval ψ)).hom.obj x :=
  fun x ↦ by
    exact (congrArg Subtype.val
      (Sets.ofPresheaf.valueToFiber.leftInverse G.functorOfPoints
        (F.toGroupoids.p.obj x)
        ((fiberFunctor ψ (F.toGroupoids.p.obj x)).obj
          (Sets.ofPresheaf.valueToFiber F.functorOfPoints
            (F.toGroupoids.p.obj x) x.unop.2)))).symm

/-- The morphism of presented groupoid fibrations associated to `ψ` is 2-isomorphic to
`map (eval ψ)`. -/
def evalMapIso {F G : AlgebraicSpace S} (ψ : F.toGroupoids ⟶ G.toGroupoids) :
    ψ ≅ map (eval ψ) :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents (fun x => eqToIso (evalMap_obj_eq ψ x))
      (by
        intro a b k
        let hobj (a : F.toGroupoids.total) : ψ.hom.obj a = (map (eval ψ)).hom.obj a :=
          evalMap_obj_eq ψ a
        change ψ.hom.map k ≫ eqToHom (hobj b) =
          eqToHom (hobj a) ≫ (map (eval ψ)).hom.map k
        have hv (a : F.toGroupoids.total) :
            G.toGroupoids.p.IsHomLift (𝟙 (F.toGroupoids.p.obj a))
              (eqToHom (hobj a)) :=
          IsHomLift.eqToHom_domain_lift_id (hobj a) (ψ.hom.w_obj a)
        letI := hv a
        letI := hv b
        letI : G.toGroupoids.p.IsHomLift (F.toGroupoids.p.map k) (ψ.hom.map k) :=
          BasedFunctor.preserves_isHomLift ψ.hom _ k
        letI : G.toGroupoids.p.IsHomLift (F.toGroupoids.p.map k)
            ((map (eval ψ)).hom.map k) :=
          BasedFunctor.preserves_isHomLift (map (eval ψ)).hom _ k
        letI : G.toGroupoids.p.IsHomLift (F.toGroupoids.p.map k)
            (ψ.hom.map k ≫ eqToHom (hobj b)) :=
          IsHomLift.comp_lift_id_right G.toGroupoids.p _ _ _
        letI : G.toGroupoids.p.IsHomLift (F.toGroupoids.p.map k)
            (eqToHom (hobj a) ≫ (map (eval ψ)).hom.map k) :=
          IsHomLift.comp_lift_id_left G.toGroupoids.p _ _ _
        letI : G.toGroupoids.p.Faithful := by
          change ((CategoryOfElements.π G.functorOfPoints).leftOp).Faithful
          infer_instance
        apply G.toGroupoids.p.map_injective
        exact (IsHomLift.fac' G.toGroupoids.p (F.toGroupoids.p.map k) _).trans
          (IsHomLift.fac' G.toGroupoids.p (F.toGroupoids.p.map k) _).symm)
      (by
        intro a
        exact IsHomLift.eqToHom_domain_lift_id (evalMap_obj_eq ψ a) (ψ.hom.w_obj a)))


end AlgebraicGeometry.AlgebraicSpace.toGroupoids
