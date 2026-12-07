module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ConstantGroup.LocallyConstantAction

/-!
# The canonical constant-group action morphism

The natural action on scheme-valued points determines a morphism of algebraic spaces.
Its carrier in the slice over the terminal algebraic space is the original `X` with its
structural morphism. No choice of an action or of a comparison isomorphism is involved.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization
open scoped MonoidalCategory
open CartesianMonoidalCategory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace AlgebraicGeometry.ConstantGroup.Action

variable {S : Scheme.{u}} {G : GrpCat.{u}} {X : AlgebraicSpace S}

/-- The original algebraic space in the slice over the terminal algebraic space. -/
abbrev carrier (X : AlgebraicSpace S) : Over (ofOver (Over.mk (𝟙 S))) :=
  Over.mk (toBase X)

/-- The domain of the action morphism, with the canonical product in the slice. -/
abbrev domain (G : GrpCat.{u}) (X : AlgebraicSpace S) :=
  (space (ofOver (Over.mk (𝟙 S))) G).X ⊗ carrier X

/-- Apply the existing point action to the two projections of a scheme-valued point. -/
def pointMap (ρ : G →* Aut X) (T : Over S) (p : ofOver T ⟶ (domain G X).left) :
    ofOver T ⟶ X :=
  LocallyConstantAction.actOfPoint ρ T (toBase (ofOver T))
    (Over.homMk (p ≫ (fst (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).left) (eq_toBase _)) (p ≫ (snd (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).left)

/-- Naturality is inherited from the existing locally constant point action. -/
theorem pointMap_naturality (ρ : G →* Aut X) (T T' : Over S) (f : T' ⟶ T)
    (p : ofOver T ⟶ (domain G X).left) :
    AlgebraicSpace.SchemeRealization.ofOverMap f ≫ pointMap ρ T p =
      pointMap ρ T' (AlgebraicSpace.SchemeRealization.ofOverMap f ≫ p) := by
  simpa only [pointMap, ← Over.homMk_comp, Category.assoc] using
    LocallyConstantAction.actOfPoint_naturality ρ T T'
      (toBase (ofOver T)) (toBase (ofOver T')) f (eq_toBase _)
      (Over.homMk (p ≫ (fst (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).left) (eq_toBase _)) (p ≫ (snd (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).left)

/-- The natural transformation on functors of points, using Yoneda to interpret each point. -/
def underlyingHom (ρ : G →* Aut X) : (domain G X).left ⟶ X where
  app T := TypeCat.ofHom fun p ↦ yonedaEquiv (pointMap ρ T.unop (yonedaEquiv.symm p))
  naturality := by
    intro T T' f
    apply ConcreteCategory.hom_ext
    intro p
    change yonedaEquiv (pointMap ρ T'.unop
        (yonedaEquiv.symm ((domain G X).left.functorOfPoints.map f p))) =
      X.functorOfPoints.map f (yonedaEquiv (pointMap ρ T.unop (yonedaEquiv.symm p)))
    calc
      _ = yonedaEquiv (pointMap ρ T'.unop
          (AlgebraicSpace.SchemeRealization.ofOverMap f.unop ≫ yonedaEquiv.symm p)) :=
        congrArg (fun q : ofOver T'.unop ⟶ (domain G X).left ↦
          yonedaEquiv (pointMap ρ T'.unop q))
          (yonedaEquiv_symm_naturality_left f.unop (domain G X).left.functorOfPoints p).symm
      _ = yonedaEquiv (AlgebraicSpace.SchemeRealization.ofOverMap f.unop ≫
          pointMap ρ T.unop (yonedaEquiv.symm p)) :=
        congrArg yonedaEquiv (pointMap_naturality ρ T.unop T'.unop f.unop _).symm
      _ = _ := (yonedaEquiv_naturality' (pointMap ρ T.unop (yonedaEquiv.symm p)) f).symm

/-- The actual action morphism in the terminal slice, determined by the natural point action. -/
def morphism (ρ : G →* Aut X) : domain G X ⟶ carrier X :=
  Over.homMk (underlyingHom ρ) ((eq_toBase _).trans (eq_toBase _).symm)

/-- Yoneda recovers the prescribed action on every scheme-valued point of the domain. -/
theorem underlyingHom_points (ρ : G →* Aut X) (T : Over S)
    (p : ofOver T ⟶ (domain G X).left) :
    p ≫ underlyingHom ρ = pointMap ρ T p := by
  apply yonedaEquiv.injective
  change yonedaEquiv (pointMap ρ T (yonedaEquiv.symm (yonedaEquiv p))) = _
  rw [Equiv.symm_apply_apply]

/-- The action morphism acts on an arbitrary group-space point by `actOfPoint`. -/
theorem morphism_points (ρ : G →* Aut X) (T : Over S)
    (a : carrier (ofOver T) ⟶ (space (ofOver (Over.mk (𝟙 S))) G).X)
    (x : carrier (ofOver T) ⟶ carrier X) :
    (lift a x ≫ morphism ρ).left =
      LocallyConstantAction.actOfPoint ρ T (toBase (ofOver T)) a x.left := by
  change (lift a x).left ≫ underlyingHom ρ = _
  rw [underlyingHom_points]
  unfold pointMap
  have ha : (Over.homMk ((lift a x).left ≫ (fst (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).left) (eq_toBase _) :
      carrier (ofOver T) ⟶ (space (ofOver (Over.mk (𝟙 S))) G).X) = a := by
    apply Over.OverMorphism.ext
    exact congrArg (fun k ↦ k.left) (lift_fst a x)
  have hx : (lift a x).left ≫ (snd (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).left = x.left :=
    congrArg (fun k ↦ k.left) (lift_snd a x)
  rw [ha, hx]

/-- On every open fibre of an arbitrary locally constant section, the morphism acts by `ρ(g)`. -/
theorem morphism_fiber (ρ : G →* Aut X) (T : Over S)
    (a : LocallyConstant T.left G) (x : carrier (ofOver T) ⟶ carrier X) (g : G) :
    AlgebraicSpace.SchemeRealization.ofOverMap (LocallyConstantAction.fiberι G T a g) ≫
        (lift ((homMulEquiv G T (toBase (ofOver T))).symm a) x ≫ morphism ρ).left =
      AlgebraicSpace.SchemeRealization.ofOverMap (LocallyConstantAction.fiberι G T a g) ≫ x.left ≫ (ρ g).hom := by
  rw [morphism_points]
  unfold LocallyConstantAction.actOfPoint
  rw [MulEquiv.apply_symm_apply]
  exact LocallyConstantAction.act_fiber ρ T a x.left g

/-- A constant group section gives exactly the original automorphism `ρ(g)`. -/
theorem morphism_const (ρ : G →* Aut X) (T : Over S) (g : G)
    (x : carrier (ofOver T) ⟶ carrier X) :
    (lift ((homMulEquiv G T (toBase (ofOver T))).symm
        (LocallyConstant.const T.left g)) x ≫ morphism ρ).left = x.left ≫ (ρ g).hom := by
  rw [morphism_points]
  exact LocallyConstantAction.actOfPoint_const ρ T (toBase (ofOver T)) g x.left

/-- The identity group point acts trivially. -/
theorem morphism_one (ρ : G →* Aut X) (T : Over S)
    (x : carrier (ofOver T) ⟶ carrier X) :
    (lift 1 x ≫ morphism ρ).left = x.left := by
  rw [morphism_points]
  exact LocallyConstantAction.actOfPoint_one ρ T (toBase (ofOver T)) x.left

/-- Multiplication of group points gives successive application of the action morphism. -/
theorem morphism_mul (ρ : G →* Aut X) (T : Over S)
    (a b : carrier (ofOver T) ⟶ (space (ofOver (Over.mk (𝟙 S))) G).X)
    (x : carrier (ofOver T) ⟶ carrier X) :
    (lift (a * b) x ≫ morphism ρ).left =
      (lift a (lift b x ≫ morphism ρ) ≫ morphism ρ).left := by
  simp only [morphism_points]
  exact LocallyConstantAction.actOfPoint_mul ρ T (toBase (ofOver T)) a b x.left

end AlgebraicGeometry.ConstantGroup.Action
