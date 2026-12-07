module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Reverse
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform

/-!
# Residue-field reindexing of cofibered categories

Categorical pullback along residue-field change reindexes a cofibered groupoid
over Artinian local algebras. Its fibers are equivalent to the original fibers
over the corresponding algebra pullbacks.
-/

@[expose] public section

open CategoryTheory Functor Limits
open scoped CategoricalPullback

universe u v w

namespace ArtinianLocalAlgCat

variable (Λ k l : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable {F : Type v} [Category.{w} F] (p : F ⥤ ArtinianLocalAlgCat Λ k)

noncomputable section

/-- The total category obtained by pulling `p` back along residue-field change. -/
abbrev residueChangeTotal :=
  CategoricalPullback (residueChangeFunctor Λ k l) p

/-- The first projection of the categorical pullback along residue-field change. -/
def residueChangeOver : residueChangeTotal Λ k l p ⥤ ArtinianLocalAlgCat Λ l :=
  CategoricalPullback.π₁ (residueChangeFunctor Λ k l) p

/-- The object map of the reindexed projection is the first component of the pullback object. -/
theorem residueChangeOver_obj (ξ : residueChangeTotal Λ k l p) :
    (residueChangeOver Λ k l p).obj ξ = ξ.fst := rfl

/-- The morphism map of the reindexed projection is the first component of the pullback map. -/
theorem residueChangeOver_map {ξ η : residueChangeTotal Λ k l p} (φ : ξ ⟶ η) :
    (residueChangeOver Λ k l p).map φ = φ.fst := rfl

namespace residueChangeOver

private theorem homLift_op {C : Type u} [Category C] {D : Type v} [Category.{w} D]
    (q : D ⥤ C) {R S : C} {a b : D} {f : R ⟶ S} {φ : a ⟶ b}
    (h : q.IsHomLift f φ) : q.op.IsHomLift f.op φ.op := by
  cases h
  exact .map _

private theorem homLift_unop {C : Type u} [Category C] {D : Type v} [Category.{w} D]
    (q : D ⥤ C) {R S : Cᵒᵖ} {a b : Dᵒᵖ} {f : R ⟶ S} {φ : a ⟶ b}
    (h : q.op.IsHomLift f φ) : q.IsHomLift f.unop φ.unop := by
  cases h
  exact .map _

private theorem stronglyCartesian_unop
    {C : Type u} [Category C] {D : Type v} [Category.{w} D]
    (q : D ⥤ C) {R S : Cᵒᵖ} {a b : Dᵒᵖ} {f : R ⟶ S} {φ : a ⟶ b}
    (h : q.op.IsStronglyCartesian f φ) : q.IsStronglyCocartesian f.unop φ.unop := by
  letI := h
  refine { toIsHomLift := homLift_unop q h.toIsHomLift, universal_property' := ?_ }
  intro b' g φ' hφ'
  have hφop : q.op.IsHomLift (g.op ≫ f) φ'.op := by
    simpa only [op_comp, Quiver.Hom.op_unop] using homLift_op q hφ'
  obtain ⟨χ, hχ, huniq⟩ :=
    @IsStronglyCartesian.universal_property' _ _ _ _ q.op _ _ _ _
      f φ h (Opposite.op b') g.op φ'.op hφop
  refine ⟨χ.unop, ⟨homLift_unop q hχ.1, ?_⟩, ?_⟩
  · exact congrArg Quiver.Hom.unop hχ.2
  · intro ψ hψ
    have heq := huniq ψ.op ⟨homLift_op q hψ.1, congrArg Quiver.Hom.op hψ.2⟩
    exact congrArg Quiver.Hom.unop heq

private theorem stronglyCocartesian_op
    {C : Type u} [Category C] {D : Type v} [Category.{w} D]
    (q : D ⥤ C) {R S : C} {a b : D} {f : R ⟶ S} {φ : a ⟶ b}
    (h : q.IsStronglyCocartesian f φ) : q.op.IsStronglyCartesian f.op φ.op := by
  refine { toIsHomLift := homLift_op q h.toIsHomLift, universal_property' := ?_ }
  intro a' g φ' hφ'
  have hφunop : q.IsHomLift (f ≫ g.unop) φ'.unop := by
    simpa only [unop_comp, Quiver.Hom.unop_op] using homLift_unop q hφ'
  obtain ⟨χ, hχ, huniq⟩ :=
    @IsStronglyCocartesian.universal_property' _ _ _ _ q _ _ _ _
      f φ h a'.unop g.unop φ'.unop hφunop
  refine ⟨χ.op, ⟨homLift_op q hχ.1, congrArg Quiver.Hom.op hχ.2⟩, ?_⟩
  intro ψ hψ
  apply Quiver.Hom.unop_inj
  exact huniq ψ.unop ⟨homLift_unop q hψ.1, congrArg Quiver.Hom.unop hψ.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackArrow [IsFibered.InGroupoids p.op]
    {X Y : residueChangeTotal Λ k l p} (φ : X ⟶ Y) :
    (residueChangeOver Λ k l p).IsStronglyCocartesian φ.fst φ := by
  let u := residueChangeFunctor Λ k l
  let q := residueChangeOver Λ k l p
  have hφ : p.IsStronglyCocartesian (p.map φ.snd) φ.snd :=
    stronglyCartesian_unop p
      (IsFibered.isStronglyCartesian_of_isCartesian p.op (p.op.map φ.snd.op) φ.snd.op)
  refine { toIsHomLift := .map _, universal_property' := ?_ }
  intro Z g φ' hφ'
  change Y.fst ⟶ Z.fst at g
  have hfst : φ'.fst = φ.fst ≫ g :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ q X Z (φ.fst ≫ g) φ' hφ').symm
  let g' := Y.iso.inv ≫ u.map g ≫ Z.iso.hom
  have hφ'snd : p.IsHomLift (p.map φ.snd ≫ g') φ'.snd := by
    apply IsHomLift.of_fac' p _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    calc
      p.map φ'.snd = X.iso.inv ≫ u.map φ'.fst ≫ Z.iso.hom := by
        dsimp only [u]
        rw [← Category.assoc, ← φ'.w', Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = p.map φ.snd ≫ g' := by
        dsimp only [g', u]
        rw [hfst, Functor.map_comp]
        simp only [← Category.assoc]
        rw [← φ.w']
  obtain ⟨χ, hχ, huniq⟩ :=
    @IsStronglyCocartesian.universal_property' _ _ _ _ p _ _ _ _
      (p.map φ.snd) φ.snd hφ Z.snd g' φ'.snd hφ'snd
  have hχmap : g' = p.map χ :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ p Y.snd Z.snd g' χ hχ.1
  let ψ : Y ⟶ Z :=
    { fst := g
      snd := χ
      w := by rw [← hχmap]; dsimp [g', u]; simp }
  refine ⟨ψ, ⟨?_, CategoricalPullback.hom_ext hfst.symm hχ.2⟩, ?_⟩
  · change q.IsHomLift (q.map ψ) ψ
    exact .map _
  · intro τ hτ
    have hτfst : τ.fst = g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ q Y Z g τ hτ.1).symm
    apply CategoricalPullback.hom_ext hτfst
    apply huniq τ.snd
    refine ⟨?_, congrArg CategoricalPullback.Hom.snd hτ.2⟩
    apply IsHomLift.of_fac' p _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    dsimp [g']
    simpa only [hτfst, Category.assoc, Iso.inv_hom_id_assoc] using
      (congrArg (fun t ↦ Y.iso.inv ≫ t) τ.w).symm

end residueChangeOver

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing along residue-field change preserves cofiberedness in groupoids. -/
instance instIsFiberedInGroupoids_residueChangeOver [IsFibered.InGroupoids p.op] :
    IsFibered.InGroupoids (residueChangeOver Λ k l p).op := by
  let u := residueChangeFunctor Λ k l
  let q := residueChangeOver Λ k l p
  have hfibered : q.op.IsFibered := by
    apply IsFibered.of_exists_isStronglyCartesian
    intro X V f
    let g := X.unop.iso.inv ≫ u.map f.unop
    let L := StronglyCartesianLift.ofIsFibered p.op (x := Opposite.op X.unop.snd) g.op
    have hL : p.obj L.source.unop = u.obj V.unop :=
      congrArg Opposite.unop L.sourceObj
    let Y : residueChangeTotal Λ k l p := ⟨V.unop, L.source.unop, eqToIso hL.symm⟩
    let φ : X.unop ⟶ Y :=
      { fst := f.unop
        snd := L.hom.unop
        w := by
          have hmap := @IsHomLift.fac' _ _ _ _ p _ _ _ _ g L.hom.unop
            (residueChangeOver.stronglyCartesian_unop p L.isStronglyCartesian).toIsHomLift
          dsimp [Y]
          rw [hmap]
          dsimp [g]
          simp [u] }
    refine ⟨Opposite.op Y, φ.op, ?_⟩
    exact residueChangeOver.stronglyCocartesian_op q
      (residueChangeOver.pullbackArrow Λ k l p φ)
  refine { toIsFibered := hfibered, all_isCartesian := ?_ }
  intro X Y φ
  exact @IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _
    q.op _ _ _ _ (q.op.map φ) φ
    (residueChangeOver.stronglyCocartesian_op q
      (residueChangeOver.pullbackArrow Λ k l p φ.unop))

namespace residueChangeOver

/-- The choice-free embedding of the fiber of `p` over `B ×_l k` into the
fiber of its residue-change reindexing over `B`. -/
def fiberMk (B : ArtinianLocalAlgCat Λ l) :
    p.Fiber ((residueChangeFunctor Λ k l).obj B) ⥤ (residueChangeOver Λ k l p).Fiber B :=
  CategoricalPullback.Fiber.reverse.functor (residueChangeFunctor Λ k l) p B

section ForwardLift

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The structural isomorphism from the strict residue-change base point to the
image of the right component of a pullback-fiber object. -/
private def fiberBaseIso {B : ArtinianLocalAlgCat Λ l}
    (X : (residueChangeOver Λ k l p).Fiber B) :
    (residueChangeFunctor Λ k l).obj B ≅ p.obj X.1.snd :=
  eqToIso (congrArg (residueChangeFunctor Λ k l).obj X.2).symm ≪≫ X.1.iso

/-- The chosen opposite-cartesian lift of the inverse structural isomorphism;
its unopposite arrow pushes the right component forward to the strict base point. -/
def fiberFwdLift [IsFibered.InGroupoids p.op] {B : ArtinianLocalAlgCat Λ l}
    (X : (residueChangeOver Λ k l p).Fiber B) :
    StronglyCartesianLift p.op (x := Opposite.op X.1.snd)
      (fiberBaseIso Λ k l p X).inv.op :=
  StronglyCartesianLift.ofIsFibered p.op (x := Opposite.op X.1.snd)
    (fiberBaseIso Λ k l p X).inv.op

/-- The unopposite source of the chosen opposite-cartesian lift lies over `B ×_l k`. -/
theorem fiberFwdLift_targetObj [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} (X : (residueChangeOver Λ k l p).Fiber B) :
    p.obj (fiberFwdLift Λ k l p X).source.unop =
      (residueChangeFunctor Λ k l).obj B := by
  exact congrArg Opposite.unop (fiberFwdLift Λ k l p X).sourceObj

/-- The unopposite arrow of the chosen opposite-cartesian lift is strongly cocartesian. -/
theorem fiberFwdLift_isStronglyCocartesian [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} (X : (residueChangeOver Λ k l p).Fiber B) :
    p.IsStronglyCocartesian (fiberBaseIso Λ k l p X).inv
      (fiberFwdLift Λ k l p X).hom.unop := by
  exact stronglyCartesian_unop p (fiberFwdLift Λ k l p X).isStronglyCartesian

set_option backward.isDefEq.respectTransparency false in
/-- A vertical pullback-fiber arrow followed by the chosen pushforward of its codomain
lifts the inverse structural isomorphism of its domain. -/
theorem fiberFwdMap_isHomLift [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} {X Y : (residueChangeOver Λ k l p).Fiber B} (φ : X ⟶ Y) :
    p.IsHomLift (fiberBaseIso Λ k l p X).inv
      (φ.1.snd ≫ (fiberFwdLift Λ k l p Y).hom.unop) := by
  rcases X with ⟨⟨BX, x, iX⟩, hX⟩
  rcases Y with ⟨⟨BY, y, iY⟩, hY⟩
  change BX = B at hX
  change BY = B at hY
  subst BX BY
  have hfst : φ.1.fst = 𝟙 B :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (residueChangeOver Λ k l p)
      ⟨B, x, iX⟩ ⟨B, y, iY⟩ (𝟙 B) φ.1 φ.2).symm
  letI := fiberFwdLift_isStronglyCocartesian Λ k l p (⟨⟨B, y, iY⟩, rfl⟩)
  apply IsHomLift.of_commsq p _ _ rfl (fiberFwdLift_targetObj Λ k l p _)
  rw [p.map_comp, Category.assoc,
    (IsHomLift.commSq p (fiberBaseIso Λ k l p (⟨⟨B, y, iY⟩, rfl⟩)).inv
      (fiberFwdLift Λ k l p (⟨⟨B, y, iY⟩, rfl⟩)).hom.unop).w]
  simpa [fiberBaseIso, hfst] using φ.1.w'


/-- The ambient arrow between chosen pushforwards induced by the cocartesian universal property. -/
def fiberFwdMapHom [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} {X Y : (residueChangeOver Λ k l p).Fiber B} (φ : X ⟶ Y) :
    (fiberFwdLift Λ k l p X).source.unop ⟶ (fiberFwdLift Λ k l p Y).source.unop :=
  @IsStronglyCocartesian.map _ _ _ _ p _ _ _ _
    (fiberBaseIso Λ k l p X).inv (fiberFwdLift Λ k l p X).hom.unop
    (fiberFwdLift_isStronglyCocartesian Λ k l p X) _ _ (𝟙 _) _
    (Category.comp_id _).symm (φ.1.snd ≫ (fiberFwdLift Λ k l p Y).hom.unop)
    (fiberFwdMap_isHomLift Λ k l p φ)

end ForwardLift

/-- The induced arrow between chosen pushforwards is vertical over the strict base point. -/
theorem fiberFwdMapHom_isHomLift [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} {X Y : (residueChangeOver Λ k l p).Fiber B} (φ : X ⟶ Y) :
    p.IsHomLift (𝟙 ((residueChangeFunctor Λ k l).obj B))
      (fiberFwdMapHom Λ k l p φ) := by
  exact @IsStronglyCocartesian.map_isHomLift _ _ _ _ p _ _ _ _
    (fiberBaseIso Λ k l p X).inv (fiberFwdLift Λ k l p X).hom.unop
    (fiberFwdLift_isStronglyCocartesian Λ k l p X) _ _ (𝟙 _)
    (fiberBaseIso Λ k l p X).inv (Category.comp_id _).symm
    (φ.1.snd ≫ (fiberFwdLift Λ k l p Y).hom.unop)
    (fiberFwdMap_isHomLift Λ k l p φ)

private theorem fiberFwdMapHom_fac [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} {X Y : (residueChangeOver Λ k l p).Fiber B} (φ : X ⟶ Y) :
    (fiberFwdLift Λ k l p X).hom.unop ≫ fiberFwdMapHom Λ k l p φ =
      φ.1.snd ≫ (fiberFwdLift Λ k l p Y).hom.unop := by
  exact @IsStronglyCocartesian.fac _ _ _ _ p _ _ _ _
    (fiberBaseIso Λ k l p X).inv (fiberFwdLift Λ k l p X).hom.unop
    (fiberFwdLift_isStronglyCocartesian Λ k l p X) _ _ (𝟙 _)
    (fiberBaseIso Λ k l p X).inv (Category.comp_id _).symm
    (φ.1.snd ≫ (fiberFwdLift Λ k l p Y).hom.unop)
    (fiberFwdMap_isHomLift Λ k l p φ)

/-- The fiber morphism induced by a vertical arrow between pullback-fiber objects. -/
def fiberFwdMap [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} {X Y : (residueChangeOver Λ k l p).Fiber B} (φ : X ⟶ Y) :
    Fiber.mk (fiberFwdLift_targetObj Λ k l p X) ⟶
      Fiber.mk (fiberFwdLift_targetObj Λ k l p Y) :=
  ⟨fiberFwdMapHom Λ k l p φ, fiberFwdMapHom_isHomLift Λ k l p φ⟩

/-- The forward fiber comparison preserves identity morphisms. -/
theorem fiberFwd_map_id [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} (X : (residueChangeOver Λ k l p).Fiber B) :
    fiberFwdMap Λ k l p (𝟙 X) = 𝟙 (Fiber.mk (fiberFwdLift_targetObj Λ k l p X)) := by
  apply Fiber.hom_ext
  change fiberFwdMapHom Λ k l p (𝟙 X) = 𝟙 _
  letI := fiberFwdLift_isStronglyCocartesian Λ k l p X
  letI := fiberFwdMapHom_isHomLift Λ k l p (𝟙 X)
  letI : p.IsHomLift (𝟙 ((residueChangeFunctor Λ k l).obj B))
      (𝟙 (fiberFwdLift Λ k l p X).source.unop) :=
    IsHomLift.id (fiberFwdLift_targetObj Λ k l p X)
  apply IsStronglyCocartesian.ext p (fiberBaseIso Λ k l p X).inv
    (fiberFwdLift Λ k l p X).hom.unop (𝟙 ((residueChangeFunctor Λ k l).obj B))
  rw [fiberFwdMapHom_fac]
  change (𝟙 X.1.snd) ≫ (fiberFwdLift Λ k l p X).hom.unop =
    (fiberFwdLift Λ k l p X).hom.unop ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The forward fiber comparison preserves composition of morphisms. -/
theorem fiberFwd_map_comp [IsFibered.InGroupoids p.op]
    {B : ArtinianLocalAlgCat Λ l} {X Y Z : (residueChangeOver Λ k l p).Fiber B}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    fiberFwdMap Λ k l p (φ ≫ ψ) = fiberFwdMap Λ k l p φ ≫ fiberFwdMap Λ k l p ψ := by
  apply Fiber.hom_ext
  change fiberFwdMapHom Λ k l p (φ ≫ ψ) =
    fiberFwdMapHom Λ k l p φ ≫ fiberFwdMapHom Λ k l p ψ
  letI := fiberFwdLift_isStronglyCocartesian Λ k l p X
  letI := fiberFwdMapHom_isHomLift Λ k l p (φ ≫ ψ)
  letI := fiberFwdMapHom_isHomLift Λ k l p φ
  letI := fiberFwdMapHom_isHomLift Λ k l p ψ
  letI : p.IsHomLift (𝟙 ((residueChangeFunctor Λ k l).obj B))
      (fiberFwdMapHom Λ k l p φ ≫ fiberFwdMapHom Λ k l p ψ) :=
    IsHomLift.comp_of_lift_id p _ _ _
  apply IsStronglyCocartesian.ext p (fiberBaseIso Λ k l p X).inv
    (fiberFwdLift Λ k l p X).hom.unop (𝟙 ((residueChangeFunctor Λ k l).obj B))
  rw [fiberFwdMapHom_fac, ← Category.assoc, fiberFwdMapHom_fac,
    Category.assoc, fiberFwdMapHom_fac]
  change (φ.1.snd ≫ ψ.1.snd) ≫ (fiberFwdLift Λ k l p Z).hom.unop =
    φ.1.snd ≫ (ψ.1.snd ≫ (fiberFwdLift Λ k l p Z).hom.unop)
  exact Category.assoc _ _ _

/-- The forward fiber comparison sends a pullback-fiber object to its chosen pushforward
in the original fiber over `B ×_l k`. -/
def fiberFwd [IsFibered.InGroupoids p.op] (B : ArtinianLocalAlgCat Λ l) :
    (residueChangeOver Λ k l p).Fiber B ⥤ p.Fiber ((residueChangeFunctor Λ k l).obj B) where
  obj X := Fiber.mk (fiberFwdLift_targetObj Λ k l p X)
  map φ := fiberFwdMap Λ k l p φ
  map_id X := fiberFwd_map_id Λ k l p X
  map_comp φ ψ := fiberFwd_map_comp Λ k l p φ ψ

/-- The object map of the forward fiber comparison is the unopposite source of the
chosen opposite-cartesian lift, equipped with its base equality. -/
theorem fiberFwd_obj [IsFibered.InGroupoids p.op] {B : ArtinianLocalAlgCat Λ l}
    (X : (residueChangeOver Λ k l p).Fiber B) :
    (fiberFwd Λ k l p B).obj X =
      Fiber.mk (fiberFwdLift_targetObj Λ k l p X) := rfl

section FiberEquivalence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option backward.isDefEq.respectTransparency false in
/-- The chosen forward lift gives a vertical isomorphism to the image of the
choice-free embedding. Its inverse comes from the cocartesian lift over a base isomorphism. -/
def fiberFwdComparisonIso [IsFibered.InGroupoids p.op] {B : ArtinianLocalAlgCat Λ l}
    (X : (residueChangeOver Λ k l p).Fiber B) :
    X ≅ (fiberMk Λ k l p B).obj ((fiberFwd Λ k l p B).obj X) := by
  rcases X with ⟨⟨BX, x, iX⟩, hX⟩
  change BX = B at hX
  subst BX
  let X : (residueChangeOver Λ k l p).Fiber B := ⟨⟨B, x, iX⟩, rfl⟩
  let q := residueChangeOver Λ k l p
  let L := fiberFwdLift Λ k l p X
  letI := fiberFwdLift_isStronglyCocartesian Λ k l p X
  letI : IsIso L.hom.unop := IsStronglyCocartesian.isIso_of_base_isIso p
    (fiberBaseIso Λ k l p X).inv L.hom.unop
  let φ : X.val ⟶ ((fiberMk Λ k l p B).obj ((fiberFwd Λ k l p B).obj X)).val :=
    { fst := 𝟙 B
      snd := L.hom.unop
      w := by
        rw [IsHomLift.fac' p (fiberBaseIso Λ k l p X).inv L.hom.unop]
        simp [fiberMk, CategoricalPullback.Fiber.reverse.obj, fiberFwd, fiberBaseIso, X] }
  letI : IsIso φ := CategoricalPullback.isIso_iff _ _ φ |>.mpr ⟨inferInstance, inferInstance⟩
  letI : q.IsHomLift (𝟙 B) φ := by
    change q.IsHomLift (q.map φ) φ
    exact .map _
  exact
    { hom := ⟨φ, inferInstance⟩
      inv := ⟨inv φ, inferInstance⟩
      hom_inv_id := by apply Fiber.hom_ext; exact IsIso.hom_inv_id φ
      inv_hom_id := by apply Fiber.hom_ext; exact IsIso.inv_hom_id φ }

set_option backward.isDefEq.respectTransparency false in
private theorem fiberMk_full (B : ArtinianLocalAlgCat Λ l) :
    (fiberMk Λ k l p B).Full := by
  refine ⟨?_⟩
  intro X Y φ
  have hfst : φ.val.fst = 𝟙 B :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (residueChangeOver Λ k l p)
      _ _ _ φ.val φ.property).symm
  have hsnd : p.IsHomLift (𝟙 ((residueChangeFunctor Λ k l).obj B)) φ.val.snd := by
    apply IsHomLift.of_commsq p _ _ X.property Y.property
    simpa [fiberMk, CategoricalPullback.Fiber.reverse.obj, hfst, Category.assoc] using
      congrArg (fun t => eqToHom X.property ≫ t ≫ eqToHom Y.property) φ.val.w.symm
  refine ⟨⟨φ.val.snd, hsnd⟩, ?_⟩
  apply Fiber.hom_ext
  change CategoricalPullback.Fiber.reverse.hom (residueChangeFunctor Λ k l) p
    (⟨φ.val.snd, hsnd⟩ : X ⟶ Y) = φ.val
  exact CategoricalPullback.hom_ext hfst.symm rfl

private theorem fiberMk_faithful (B : ArtinianLocalAlgCat Λ l) :
    (fiberMk Λ k l p B).Faithful := by
  refine ⟨?_⟩
  intro X Y φ ψ h
  apply Fiber.hom_ext
  exact congrArg (fun t => t.val.snd) h

/-- The choice-free fiber embedding is an equivalence for a cofibered groupoid. -/
instance fiberMk_isEquivalence [IsFibered.InGroupoids p.op] (B : ArtinianLocalAlgCat Λ l) :
    (fiberMk Λ k l p B).IsEquivalence := by
  refine { faithful := fiberMk_faithful Λ k l p B
           full := fiberMk_full Λ k l p B
           essSurj := ⟨?_⟩ }
  intro X
  exact ⟨(fiberFwd Λ k l p B).obj X, ⟨(fiberFwdComparisonIso Λ k l p X).symm⟩⟩

end FiberEquivalence

end residueChangeOver

/-- A functor over the residue-field base induces a functor between the residue-change reindexings. -/
def residueChangeOverMap {G : Type v} [Category.{w} G]
    (q : G ⥤ ArtinianLocalAlgCat Λ k) (φ : F ⥤ G) (hφ : φ ⋙ q = p) :
    residueChangeTotal Λ k l p ⥤ residueChangeTotal Λ k l q :=
  CategoricalPullback.map
    (CatCospanTransform.ofIso
      (rightUnitor (residueChangeFunctor Λ k l) ≪≫
        (leftUnitor (residueChangeFunctor Λ k l)).symm)
      (rightUnitor p ≪≫ eqToIso hφ.symm))

/-- The induced functor on residue-change reindexings preserves the first object component. -/
theorem residueChangeOverMap_fst {G : Type v} [Category.{w} G]
    (q : G ⥤ ArtinianLocalAlgCat Λ k) (φ : F ⥤ G) (hφ : φ ⋙ q = p)
    (ξ : residueChangeTotal Λ k l p) :
    ((residueChangeOverMap Λ k l p q φ hφ).obj ξ).fst = ξ.fst := rfl

end

end ArtinianLocalAlgCat
