module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition.Choice
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition.RefinementMap

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Scheme.Compactification
open Compactification.Of
open Scheme.DerivedQCoh

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Compactification.Of

/-- Geometric data of a dense refinement of complete compactification diagrams.
No functor comparison or compositor-compatibility conclusion is part of this layer. -/
structure UpperShriekCompGeometry
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g) where
  /-- The refinement map for the compactification of `f`. -/
  map_f : C.P_f ⟶ D.P_f
  /-- The refinement map for the compactification of `g`. -/
  map_g : C.P_g ⟶ D.P_g
  /-- The refinement map between the intermediate compactifications. -/
  map_bar : ambient C.P_bar ⟶ ambient D.P_bar
  /-- The induced refinement map for the compactification of `f ≫ g`. -/
  map_fg : comp f g C.P_g C.P_bar ⟶ comp f g D.P_g D.P_bar
  /-- The intermediate refinement is compatible with the comparison maps `k`. -/
  map_k : ambientMap map_f ≫ D.k = C.k ≫ map_bar
  /-- The intermediate refinement lies over the refinement of the compactification of `g`. -/
  map_bar_over_g :
    map_bar ≫ ambientMorphism D.P_bar = ambientMorphism C.P_bar ≫ ambientMap map_g
  /-- The intermediate refinement restricts to the identity on the common open interior. -/
  map_bar_interior : ι C.P_bar ≫ map_bar = ι D.P_bar
  /-- The composite refinement has `map_bar` as its ambient map. -/
  map_fg_ambient : ambientMap map_fg = map_bar
  /-- The source compactification of `f` has dense interior. -/
  dense_f : IsDominant (ι C.P_f)
  /-- The source compactification of `g` has dense interior. -/
  dense_g : IsDominant (ι C.P_g)
  /-- The source intermediate compactification has dense interior. -/
  dense_bar : IsDominant (ι C.P_bar)
  /-- The source composite compactification has dense interior. -/
  dense_fg : IsDominant (ι (comp f g C.P_g C.P_bar))

/-- A geometric refinement with specified realizations of its canonical mates.
Each comparison is anchored by the counit/base-change specification for its
actual geometric map. The middle comparison uses `map_bar`, through
`map_fg_ambient`, and the composed proper adjunctions. Compatibility with the
compositor is a theorem, not constructor input. -/
structure UpperShriekCompRefinement
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g) extends UpperShriekCompGeometry f g C D where
  /-- The canonical upper-shriek comparison induced by `map_f`. -/
  upper_f :
    upperShriek f C.P_f C.A_f.plus ≅ upperShriek f D.P_f D.A_f.plus
  /-- The canonical upper-shriek comparison induced by `map_g`. -/
  upper_g :
    upperShriek g C.P_g C.A_g.plus ≅ upperShriek g D.P_g D.A_g.plus
  /-- The canonical upper-shriek comparison induced by `map_fg`. -/
  upper_fg :
    upperShriek (f ≫ g) (comp f g C.P_g C.P_bar) C.A_fg.plus ≅
      upperShriek (f ≫ g) (comp f g D.P_g D.P_bar) D.A_fg.plus
  /-- The comparison between the middle terms in the two compositor constructions. -/
  upper_middle :
    upperShriekCompMiddle C ≅ upperShriekCompMiddle D
  /-- The `f` comparison is the mate for the actual `map_f`. -/
  upper_f_spec : IsUpperShriekRefinementMap map_f C.A_f D.A_f upper_f.hom
  /-- The `g` comparison is the mate for the actual `map_g`. -/
  upper_g_spec : IsUpperShriekRefinementMap map_g C.A_g D.A_g upper_g.hom
  /-- The composite comparison is the mate for the actual `map_fg`. -/
  upper_fg_spec : IsUpperShriekRefinementMap map_fg C.A_fg D.A_fg upper_fg.hom
  /-- The middle comparison is the mate for the same ambient refinement, with the
  right adjoints composed before restriction. -/
  upper_middle_spec :
    IsUpperShriekRefinementMap map_fg C.compositeModel D.compositeModel
      (C.middleReassoc ≪≫ upper_middle ≪≫ D.middleReassoc.symm).hom

namespace UpperShriekCompRefinement

/-- Reassociation transports the identity mate to the middle term. -/
theorem middle_refl_spec
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    IsUpperShriekRefinementMap (𝟙 (comp f g C.P_g C.P_bar))
      C.compositeModel C.compositeModel
      (C.middleReassoc ≪≫ Iso.refl _ ≪≫ C.middleReassoc.symm).hom := sorry

/-- Reassociation transports the composite of two middle mates to the outer mate. -/
theorem middle_trans_spec
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D E : UpperShriekCompChoice f g}
    (R : UpperShriekCompRefinement f g C D)
    (R' : UpperShriekCompRefinement f g D E) :
    IsUpperShriekRefinementMap (R.map_fg ≫ R'.map_fg)
      C.compositeModel E.compositeModel
      (C.middleReassoc ≪≫ (R.upper_middle ≪≫ R'.upper_middle) ≪≫
        E.middleReassoc.symm).hom := sorry

/-- Identity geometric refinement, with identity comparison data. Only the density
properties of the source are needed; all mate-specification obligations are proofs. -/
def refl
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g)
    (dense_f : IsDominant (ι C.P_f)) (dense_g : IsDominant (ι C.P_g))
    (dense_bar : IsDominant (ι C.P_bar))
    (dense_fg : IsDominant (ι (comp f g C.P_g C.P_bar))) :
    UpperShriekCompRefinement f g C C where
  map_f := 𝟙 _
  map_g := 𝟙 _
  map_bar := 𝟙 _
  map_fg := 𝟙 _
  map_k := by
    change 𝟙 _ ≫ C.k = C.k ≫ 𝟙 _
    simp
  map_bar_over_g := by
    change 𝟙 _ ≫ ambientMorphism C.P_bar = ambientMorphism C.P_bar ≫ 𝟙 _
    simp
  map_bar_interior := by simp
  map_fg_ambient := rfl
  dense_f := dense_f
  dense_g := dense_g
  dense_bar := dense_bar
  dense_fg := dense_fg
  upper_f := Iso.refl _
  upper_g := Iso.refl _
  upper_fg := Iso.refl _
  upper_middle := Iso.refl _
  upper_f_spec := isUpperShriekRefinementMap_id C.P_f C.A_f
  upper_g_spec := isUpperShriekRefinementMap_id C.P_g C.A_g
  upper_fg_spec := isUpperShriekRefinementMap_id _ C.A_fg
  upper_middle_spec := middle_refl_spec C

/-- Compose geometric refinements and their specified mates. The comparison data
are the actual composites, and their specifications follow by mate composition. -/
def trans
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D E : UpperShriekCompChoice f g}
    (R : UpperShriekCompRefinement f g C D)
    (R' : UpperShriekCompRefinement f g D E) :
    UpperShriekCompRefinement f g C E where
  map_f := R.map_f ≫ R'.map_f
  map_g := R.map_g ≫ R'.map_g
  map_bar := R.map_bar ≫ R'.map_bar
  map_fg := R.map_fg ≫ R'.map_fg
  map_k := by
    change (ambientMap R.map_f ≫ ambientMap R'.map_f) ≫ E.k =
      C.k ≫ (R.map_bar ≫ R'.map_bar)
    rw [Category.assoc, R'.map_k, ← Category.assoc, R.map_k, Category.assoc]
  map_bar_over_g := by
    change (R.map_bar ≫ R'.map_bar) ≫ ambientMorphism E.P_bar =
      ambientMorphism C.P_bar ≫ (ambientMap R.map_g ≫ ambientMap R'.map_g)
    rw [Category.assoc, R'.map_bar_over_g, ← Category.assoc, R.map_bar_over_g,
      Category.assoc]
  map_bar_interior := by
    rw [← Category.assoc, R.map_bar_interior]
    exact R'.map_bar_interior
  map_fg_ambient := by
    change ambientMap R.map_fg ≫ ambientMap R'.map_fg = R.map_bar ≫ R'.map_bar
    rw [R.map_fg_ambient, R'.map_fg_ambient]
    rfl
  dense_f := R.dense_f
  dense_g := R.dense_g
  dense_bar := R.dense_bar
  dense_fg := R.dense_fg
  upper_f := R.upper_f ≪≫ R'.upper_f
  upper_g := R.upper_g ≪≫ R'.upper_g
  upper_fg := R.upper_fg ≪≫ R'.upper_fg
  upper_middle := R.upper_middle ≪≫ R'.upper_middle
  upper_f_spec := R.upper_f_spec.comp R'.upper_f_spec
  upper_g_spec := R.upper_g_spec.comp R'.upper_g_spec
  upper_fg_spec := R.upper_fg_spec.comp R'.upper_fg_spec
  upper_middle_spec := middle_trans_spec R R'

/-- Associativity of refinement composition includes the cocycle law for all four
canonical comparison isomorphisms. -/
theorem trans_assoc
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D E F : UpperShriekCompChoice f g}
    (R : UpperShriekCompRefinement f g C D)
    (R' : UpperShriekCompRefinement f g D E)
    (R'' : UpperShriekCompRefinement f g E F) :
    (R.trans R').trans R'' = R.trans (R'.trans R'') := sorry

/-- Build a refinement from geometry and comparisons satisfying the actual mate
specifications. Neither compositor-compatibility equation is required. -/
def of
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D : UpperShriekCompChoice f g}
    (map_f : C.P_f ⟶ D.P_f) (map_g : C.P_g ⟶ D.P_g)
    (map_bar : ambient C.P_bar ⟶ ambient D.P_bar)
    (map_fg : comp f g C.P_g C.P_bar ⟶ comp f g D.P_g D.P_bar)
    (map_k : ambientMap map_f ≫ D.k = C.k ≫ map_bar)
    (map_bar_over_g :
      map_bar ≫ ambientMorphism D.P_bar = ambientMorphism C.P_bar ≫ ambientMap map_g)
    (map_bar_interior : ι C.P_bar ≫ map_bar = ι D.P_bar)
    (map_fg_ambient : ambientMap map_fg = map_bar)
    (dense_f : IsDominant (ι C.P_f)) (dense_g : IsDominant (ι C.P_g))
    (dense_bar : IsDominant (ι C.P_bar))
    (dense_fg : IsDominant (ι (comp f g C.P_g C.P_bar)))
    (upper_f : upperShriek f C.P_f C.A_f.plus ≅ upperShriek f D.P_f D.A_f.plus)
    (upper_g : upperShriek g C.P_g C.A_g.plus ≅ upperShriek g D.P_g D.A_g.plus)
    (upper_fg :
      upperShriek (f ≫ g) (comp f g C.P_g C.P_bar) C.A_fg.plus ≅
        upperShriek (f ≫ g) (comp f g D.P_g D.P_bar) D.A_fg.plus)
    (upper_middle : upperShriekCompMiddle C ≅ upperShriekCompMiddle D)
    (upper_f_spec : IsUpperShriekRefinementMap map_f C.A_f D.A_f upper_f.hom)
    (upper_g_spec : IsUpperShriekRefinementMap map_g C.A_g D.A_g upper_g.hom)
    (upper_fg_spec : IsUpperShriekRefinementMap map_fg C.A_fg D.A_fg upper_fg.hom)
    (upper_middle_spec :
      IsUpperShriekRefinementMap map_fg C.compositeModel D.compositeModel
        (C.middleReassoc ≪≫ upper_middle ≪≫ D.middleReassoc.symm).hom) :
    UpperShriekCompRefinement f g C D where
  map_f := map_f
  map_g := map_g
  map_bar := map_bar
  map_fg := map_fg
  map_k := map_k
  map_bar_over_g := map_bar_over_g
  map_bar_interior := map_bar_interior
  map_fg_ambient := map_fg_ambient
  dense_f := dense_f
  dense_g := dense_g
  dense_bar := dense_bar
  dense_fg := dense_fg
  upper_f := upper_f
  upper_g := upper_g
  upper_fg := upper_fg
  upper_middle := upper_middle
  upper_f_spec := upper_f_spec
  upper_g_spec := upper_g_spec
  upper_fg_spec := upper_fg_spec
  upper_middle_spec := upper_middle_spec

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Build the four refinement comparisons from the actual exceptional `α` maps.
Only geometry and right-adjoint models are supplied; no comparison isomorphism or
compatibility conclusion is constructor input. The middle comparison uses the
same ambient map as `map_fg`, through `map_fg_ambient`. -/
noncomputable def ofExceptional
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D : UpperShriekCompChoice f g}
    (R : UpperShriekCompGeometry f g C D)
    [IsProper (ambientMap R.map_f)] [IsProper (ambientMap R.map_g)]
    [IsProper (ambientMap R.map_fg)]
    (A_f : PlusRightAdjoint (ambientMap R.map_f))
    (A_g : PlusRightAdjoint (ambientMap R.map_g))
    (A_fg : PlusRightAdjoint (ambientMap R.map_fg))
    (hpre_f : ambientMap R.map_f ⁻¹ᵁ (ι D.P_f).opensRange = (ι C.P_f).opensRange)
    (hpre_g : ambientMap R.map_g ⁻¹ᵁ (ι D.P_g).opensRange = (ι C.P_g).opensRange)
    (hpre_fg : ambientMap R.map_fg ⁻¹ᵁ (ι (comp f g D.P_g D.P_bar)).opensRange =
      (ι (comp f g C.P_g C.P_bar)).opensRange) :
    UpperShriekCompRefinement f g C D where
  toUpperShriekCompGeometry := R
  upper_f := upperShriekRefinementAlphaIso R.map_f C.A_f D.A_f A_f hpre_f
  upper_g := upperShriekRefinementAlphaIso R.map_g C.A_g D.A_g A_g hpre_g
  upper_fg := upperShriekRefinementAlphaIso R.map_fg C.A_fg D.A_fg A_fg hpre_fg
  upper_middle := C.middleReassoc.symm ≪≫
    upperShriekRefinementAlphaIso R.map_fg C.compositeModel D.compositeModel A_fg hpre_fg ≪≫
      D.middleReassoc
  upper_f_spec := upperShriekRefinementAlpha_spec R.map_f C.A_f D.A_f A_f hpre_f
  upper_g_spec := upperShriekRefinementAlpha_spec R.map_g C.A_g D.A_g A_g hpre_g
  upper_fg_spec := upperShriekRefinementAlpha_spec R.map_fg C.A_fg D.A_fg A_fg hpre_fg
  upper_middle_spec := by
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id,
      Iso.trans_refl, upperShriekRefinementAlphaIso, asIso_hom] using
      (upperShriekRefinementAlpha_spec R.map_fg C.compositeModel D.compositeModel A_fg hpre_fg)

/-- Vertical composition of the actual mates is compatible with proper composition
(Stacks 0ATQ), using right-adjoint uniqueness for the composed proper maps. -/
theorem mapOfRight_vcomp
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D : UpperShriekCompChoice f g} (R : UpperShriekCompRefinement f g C D) :
    R.upper_fg ≪≫ upperShriekProperComparison f g D =
      upperShriekProperComparison f g C ≪≫ R.upper_middle := sorry

/-- Pasting the actual open-base-change mates around the intermediate geometric
square gives the same outer mate (Stacks 0ATQ and 0ATR). -/
theorem mapOfRight_hcomp
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D : UpperShriekCompChoice f g} (R : UpperShriekCompRefinement f g C D) :
    R.upper_middle ≪≫ upperShriekOpenComparison D =
      upperShriekOpenComparison C ≪≫
        Functor.isoWhiskerRight R.upper_g (upperShriek f C.P_f C.A_f.plus) ≪≫
        Functor.isoWhiskerLeft (upperShriek g D.P_g D.A_g.plus) R.upper_f := sorry

end UpperShriekCompRefinement

/-- The geometric common-refinement assertion of Stacks 0ATU, before adding any
right-adjoint mate realizations. -/
theorem exists_upperShriekCompCommonGeometry
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g) :
    ∃ E : UpperShriekCompChoice f g,
      Nonempty (UpperShriekCompGeometry f g E C) ∧
        Nonempty (UpperShriekCompGeometry f g E D) := sorry

/-- A common dense refinement of two complete compactification diagrams. -/
structure UpperShriekCompCommonRefinement
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g) where
  /-- The complete compactification diagram refining both inputs. -/
  choice : UpperShriekCompChoice f g
  /-- Its refinement map to the first input. -/
  left : UpperShriekCompRefinement f g choice C
  /-- Its refinement map to the second input. -/
  right : UpperShriekCompRefinement f g choice D

namespace UpperShriekCompCommonRefinement

/-- Package a complete compactification diagram and its two dense refinement diagrams. -/
def of
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D : UpperShriekCompChoice f g} (choice : UpperShriekCompChoice f g)
    (left : UpperShriekCompRefinement f g choice C)
    (right : UpperShriekCompRefinement f g choice D) :
    UpperShriekCompCommonRefinement f g C D where
  choice := choice
  left := left
  right := right

/-- The three 0AA0 comparison isomorphisms obtained from a common refinement are
independent of that common refinement, by cofilteredness and the mate cocycle law. -/
theorem comparisons_independent
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {C D : UpperShriekCompChoice f g}
    (R R' : UpperShriekCompCommonRefinement f g C D) :
    R.left.upper_f.symm ≪≫ R.right.upper_f =
        R'.left.upper_f.symm ≪≫ R'.right.upper_f ∧
      R.left.upper_g.symm ≪≫ R.right.upper_g =
        R'.left.upper_g.symm ≪≫ R'.right.upper_g ∧
      R.left.upper_fg.symm ≪≫ R.right.upper_fg =
        R'.left.upper_fg.symm ≪≫ R'.right.upper_fg := sorry

end UpperShriekCompCommonRefinement

/-- Any two complete diagrams admit a common geometric refinement and realizations
of its canonical mates. Only existence is asserted; no data is chosen from it. -/
theorem exists_upperShriekCompCommonRefinement
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g) :
    Nonempty (UpperShriekCompCommonRefinement f g C D) := sorry

/-- The displayed proper and open comparisons are the two factors of the compositor. -/
theorem upperShriekCompIso_factorization
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C : UpperShriekCompChoice f g) :
    C.compIso f g = upperShriekProperComparison f g C ≪≫
      upperShriekOpenComparison C := by
  apply Iso.ext
  simp [UpperShriekCompChoice.compIso, upperShriekProperComparison,
    upperShriekOpenComparison]
  rfl

/-- The compositor is natural for a dense refinement diagram. Its proper-composition
and open-base-change pieces are compatible by vertical and horizontal composition of
right mates. -/
theorem upperShriekCompIso_natural_of_refinement
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g)
    (R : UpperShriekCompRefinement f g C D) :
    R.upper_fg ≪≫ D.compIso f g =
      C.compIso f g ≪≫
        Functor.isoWhiskerRight R.upper_g
          (upperShriek f C.P_f C.A_f.plus) ≪≫
        Functor.isoWhiskerLeft (upperShriek g D.P_g D.A_g.plus)
          R.upper_f := by
  rw [upperShriekCompIso_factorization f g C, upperShriekCompIso_factorization f g D]
  calc
    R.upper_fg ≪≫ (upperShriekProperComparison f g D ≪≫
        upperShriekOpenComparison D) =
        (R.upper_fg ≪≫ upperShriekProperComparison f g D) ≪≫
          upperShriekOpenComparison D := by simp only [Iso.trans_assoc]
    _ = (upperShriekProperComparison f g C ≪≫ R.upper_middle) ≪≫
          upperShriekOpenComparison D := by rw [R.mapOfRight_vcomp]
    _ = upperShriekProperComparison f g C ≪≫
          (R.upper_middle ≪≫ upperShriekOpenComparison D) := by
            simp only [Iso.trans_assoc]
    _ = upperShriekProperComparison f g C ≪≫
          (upperShriekOpenComparison C ≪≫
            Functor.isoWhiskerRight R.upper_g (upperShriek f C.P_f C.A_f.plus) ≪≫
            Functor.isoWhiskerLeft (upperShriek g D.P_g D.A_g.plus) R.upper_f) := by
              rw [R.mapOfRight_hcomp]
    _ = _ := by simp only [Iso.trans_assoc]

/-- The canonical compositor is independent of two complete compatible choices: after
passing through any common dense refinement, the comparison square for `(f ≫ g) !`,
`g !`, and `f !` commutes. -/
theorem upperShriekCompIso_independent
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C D : UpperShriekCompChoice f g)
    (R : UpperShriekCompCommonRefinement f g C D) :
    ((UpperShriekCompRefinement.upper_fg R.left).symm ≪≫
        UpperShriekCompRefinement.upper_fg R.right) ≪≫ D.compIso f g =
      C.compIso f g ≪≫
        Functor.isoWhiskerRight
          ((UpperShriekCompRefinement.upper_g R.left).symm ≪≫
            UpperShriekCompRefinement.upper_g R.right)
          (upperShriek f C.P_f C.A_f.plus) ≪≫
        Functor.isoWhiskerLeft (upperShriek g D.P_g D.A_g.plus)
          ((UpperShriekCompRefinement.upper_f R.left).symm ≪≫
            UpperShriekCompRefinement.upper_f R.right) := sorry

end Scheme.Compactification.Of
end AlgebraicGeometry
