module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import ReasLib.Topology.Category.TopCat.Limits.Recognition

/-!
# Explicit affine directed limits

This leaf provides the explicit affine candidate and comparison cone for a
directed inverse diagram of affine schemes.  It complements Mathlib's generic
limit-cone API with a named `Spec (colimit Γ)` construction.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Limit.DirectedAffine

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})

/-- A directed inverse diagram with affine transition morphisms admits a limit
cone in `Scheme`. -/
@[stacks 01YX]
theorem nonemptyCone
    (D : OrderDual I ⥤ Scheme.{u})
    [∀ {i j : OrderDual I} (f : i ⟶ j), IsAffineHom (D.map f)] :
    Nonempty (LimitCone D) := sorry

/-- A limit of a directed inverse diagram of nonempty quasi-compact schemes
with affine transition morphisms is nonempty. -/
theorem nonempty_of_isLimit
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : OrderDual I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i : OrderDual I, Nonempty (D.obj i)]
    [∀ i : OrderDual I, CompactSpace (D.obj i)] :
    Nonempty c.pt :=
  AlgebraicGeometry.Scheme.nonempty_of_isLimit D c hc

variable [∀ i, IsAffine (D.obj i)]

/-- The explicit affine candidate `Spec (colimit (D.op ⋙ Scheme.Γ))` for a
directed inverse diagram of affine schemes. -/
noncomputable abbrev scheme : Scheme.{u} :=
  Spec (colimit (D.op ⋙ Scheme.Γ))

/-- The canonical cone from `scheme D` to the stages of `D`. -/
noncomputable abbrev cone : Cone D :=
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    D.whiskerLeft ΓSpec.adjunction.unit
  have (i : OrderDual I) : IsIso (α.app i) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  (Cone.postcompose (asIso α).inv).obj <|
    Scheme.Spec.mapCone (coneOfCoconeLeftOp (colimit.cocone (D.op ⋙ Scheme.Γ)))

/-- The projection of the explicit affine limit cone at a stage. -/
@[simp]
theorem cone_π_app (i : OrderDual I) :
    (cone D).π.app i =
      Spec.map (colimit.ι (D.op ⋙ Scheme.Γ) (Opposite.op i)) ≫ (D.obj i).isoSpec.inv := sorry

/-- The explicit affine cone is a limit cone in `Scheme`. -/
@[stacks 01YW]
noncomputable def cone_isLimit : IsLimit (cone D) :=
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    D.whiskerLeft ΓSpec.adjunction.unit
  have (i : OrderDual I) : IsIso (α.app i) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  (IsLimit.postcomposeInvEquiv (asIso α) _).symm <|
    isLimitOfPreserves Scheme.Spec <|
      isLimitConeOfCoconeLeftOp (D ⋙ Scheme.Γ.rightOp) (colimit.isColimit _)

end

end AlgebraicGeometry.Scheme.Limit.DirectedAffine

namespace AlgebraicGeometry

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ {i j : OrderDual I} (f : i ⟶ j), IsAffineHom (D.map f)]

/-- The projections of a point of a cone over a directed inverse system of schemes are
compatible with every transition morphism. -/
theorem limitPointProjectionCompatible_of_directedAffineTransition
    (c : Cone D) {i j : OrderDual I} (f : i ⟶ j) (x : c.pt) :
    (D.map f) ((c.π.app i) x) = (c.π.app j) x := sorry

end


namespace Scheme.Limit.DirectedAffine

section


variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

set_option backward.isDefEq.respectTransparency false in
/-- For a limiting cone of a directed inverse system of schemes with affine transition
morphisms, the canonical map from its points to compatible families of stagewise points is
bijective. -/
@[stacks 0CUE]
theorem bijective_sectionOfCone (c : Cone D) (hc : IsLimit c) :
    Function.Bijective (Types.sectionOfCone (Scheme.forget.mapCone c)) := by
  classical
  letI {i j : OrderDual I} (f : i ⟶ j) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  constructor
  · intro x y hxy
    apply (TopologicalSpace.IsTopologicalBasis.eq_iff
      (isBasis_preimage_isAffineOpen D c hc)).2
    rintro _ ⟨_, ⟨i, U, _, rfl⟩, rfl⟩
    change c.π.app i x ∈ U ↔ c.π.app i y ∈ U
    rw [show c.π.app i x = c.π.app i y from congrArg (fun s ↦ s.val i) hxy]
  · intro x
    -- The residue-field spectra form an actual scheme diagram over `D`.
    let K (i : OrderDual I) := Spec ((D.obj i).residueField (x.val i))
    let a (i : OrderDual I) : K i ⟶ D.obj i :=
      (D.obj i).fromSpecResidueField (x.val i)
    let m {i j : OrderDual I} (f : i ⟶ j) : K i ⟶ K j :=
      Spec.map ((D.map f).residueFieldMap (x.val i)) ≫
        Spec.map ((D.obj j).residueFieldCongr (x.property f).symm).hom
    have hm {i j : OrderDual I} (f : i ⟶ j) : m f ≫ a j = a i ≫ D.map f := by
      dsimp only [m, a]
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
      exact (D.map f).SpecMap_residueFieldMap_fromSpecResidueField (x.val i)
    let V : OrderDual I ⥤ Scheme :=
      { obj := K
        map := m
        map_id := fun i ↦ by
          rw [← cancel_mono (a i), hm]
          simp
        map_comp := fun f g ↦ by
          rw [← cancel_mono (a _), hm, Category.assoc, hm,
            ← Category.assoc, hm, Category.assoc, D.map_comp] }
    let α : V ⟶ D := { app := a, naturality := fun _ _ f ↦ hm f }
    letI (i : OrderDual I) : IsAffine (V.obj i) :=
      inferInstanceAs (IsAffine (Spec ((D.obj i).residueField (x.val i))))
    letI {i j : OrderDual I} (f : i ⟶ j) : IsAffineHom (V.map f) :=
      isAffineHom_of_isAffine _
    letI (i : OrderDual I) : Nonempty (V.obj i) :=
      inferInstanceAs (Nonempty (Spec ((D.obj i).residueField (x.val i))))
    letI (i : OrderDual I) : CompactSpace (V.obj i) := inferInstance
    obtain ⟨z⟩ := Scheme.nonempty_of_isLimit V (cone V) (cone_isLimit V)
    let s : Cone D := (Cone.postcompose α).obj (cone V)
    refine ⟨hc.lift s z, ?_⟩
    apply Subtype.ext
    funext i
    change c.π.app i (hc.lift s z) = x.val i
    have hfac : c.π.app i (hc.lift s z) = a i ((cone V).π.app i z) :=
      congrArg (fun f : s.pt ⟶ D.obj i ↦ f z) (hc.fac s i)
    exact hfac.trans (Scheme.fromSpecResidueField_apply (X := D.obj i)
      (x.val i) ((cone V).π.app i z))

/-- The underlying-topological-space functor preserves limits of directed
inverse diagrams of schemes whose transition morphisms are affine. -/
instance preservesLimit_forgetToTop : PreservesLimit D Scheme.forgetToTop := sorry

end


end Scheme.Limit.DirectedAffine

section

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D)
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

/-- A limiting cone of a directed inverse diagram of schemes with affine
transition morphisms remains limiting on underlying topological spaces. -/
@[stacks 0CUF]
noncomputable def isLimit_forgetToTop_mapCone_of_directedAffineTransition
    (hc : IsLimit c) : IsLimit (Scheme.forgetToTop.mapCone c) :=
  isLimitOfPreserves Scheme.forgetToTop hc

end

end AlgebraicGeometry
