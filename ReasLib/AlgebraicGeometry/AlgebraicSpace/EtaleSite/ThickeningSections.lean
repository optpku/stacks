module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ThickeningSections.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Subcanonical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Big
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Sites.Coverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage

/-!
# Fixed sections for an étale extension along a thickening

For `i : X ⟶ Y` and `U` étale over `X`, the relative section presheaf sends
`t : T ⟶ Y` to `Hom_X(T ×_Y X, U)`. Its carrier and maps are defined before
any assertion of algebraicity. In fact this construction works for every `i`.
In particular it applies to arbitrary thickenings, without a finite order bound.

The category `AlgebraicSpace S` has morphisms in `Type (u + 1)`. Accordingly
these presheaves and sheaves take values in `Type (u + 1)`, even on scheme test
objects. For closed immersions, `Small.presheaf` supplies a specified `Type u`
carrier on scheme tests, and `smallComparison` below compares its universe lift
with this unchanged large presheaf. Algebraicity of the small carrier is a
separate question, not an input to these section constructions.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ThickeningSections

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Fixed relative sections on all algebraic spaces over `Y`. -/
def presheaf (i : X ⟶ Y) (U : spacesEtaleSite X) :
    (Over Y)ᵒᵖ ⥤ Type (u + 1) :=
  (Over.pullback i).op ⋙ yoneda.obj (Over.mk U.hom)

/-- The relative-section specification, with explicit maps in both directions. -/
def sectionEquiv (i : X ⟶ Y) (U : spacesEtaleSite X)
    {T : AlgebraicSpace S} (t : T ⟶ Y) :
    (presheaf i U).obj (op (Over.mk t)) ≃
      {s : pullback t i ⟶ U.left // s ≫ U.hom = pullback.snd t i} where
  toFun s := ⟨s.left, s.w⟩
  invFun s := Over.homMk s.val s.property
  left_inv s := Over.OverMorphism.ext rfl
  right_inv s := by rfl

/-- Restriction is precomposition with the canonical base-changed arrow. -/
def restrict (i : X ⟶ Y) (U : spacesEtaleSite X) {T T' : Over Y}
    (f : T ⟶ T') (s : (presheaf i U).obj (op T')) :
    (presheaf i U).obj (op T) :=
  (Over.pullback i).map f ≫ s

@[simp]
theorem presheaf_map (i : X ⟶ Y) (U : spacesEtaleSite X) {T T' : Over Y}
    (f : T ⟶ T') (s : (presheaf i U).obj (op T')) :
    (presheaf i U).map f.op s = restrict i U f s := rfl

/-- On underlying spaces restriction is pullback followed by composition. -/
theorem restrict_left (i : X ⟶ Y) (U : spacesEtaleSite X) {T T' : Over Y}
    (f : T ⟶ T') (s : (presheaf i U).obj (op T')) :
    (restrict i U f s).left =
      pullback.lift (pullback.fst T.hom i ≫ f.left) (pullback.snd T.hom i)
        (by simp [pullback.condition]) ≫ s.left := rfl

@[simp]
theorem restrict_id (i : X ⟶ Y) (U : spacesEtaleSite X) {T : Over Y}
    (s : (presheaf i U).obj (op T)) : restrict i U (𝟙 T) s = s := by
  change (Over.pullback i).map (𝟙 T) ≫ s = s
  rw [(Over.pullback i).map_id]
  exact Category.id_comp s

theorem restrict_comp (i : X ⟶ Y) (U : spacesEtaleSite X) {T T' T'' : Over Y}
    (f : T ⟶ T') (g : T' ⟶ T'') (s : (presheaf i U).obj (op T'')) :
    restrict i U (f ≫ g) s = restrict i U f (restrict i U g s) := by
  change (Over.pullback i).map (f ≫ g) ≫ s =
    (Over.pullback i).map f ≫ ((Over.pullback i).map g ≫ s)
  rw [Functor.map_comp]
  exact Category.assoc _ _ _

/-- A general map of étale objects acts by postcomposition, over `X`. -/
def map (i : X ⟶ Y) {U V : spacesEtaleSite X} (φ : U ⟶ V) :
    presheaf i U ⟶ presheaf i V :=
  Functor.whiskerLeft (Over.pullback i).op (yoneda.map (Over.homMk φ.left φ.w))

/-- The postcomposition formula at every test object. -/
@[simp]
theorem map_app_left (i : X ⟶ Y) {U V : spacesEtaleSite X} (φ : U ⟶ V)
    (T : Over Y) (s : (presheaf i U).obj (op T)) :
    ((map i φ).app (op T) s).left = s.left ≫ φ.left := rfl

@[simp]
theorem map_id (i : X ⟶ Y) (U : spacesEtaleSite X) : map i (𝟙 U) = 𝟙 _ := by
  ext T s
  apply Over.OverMorphism.ext
  change s.left ≫ 𝟙 U.left = s.left
  exact Category.comp_id s.left

theorem map_comp (i : X ⟶ Y) {U V W : spacesEtaleSite X}
    (φ : U ⟶ V) (ψ : V ⟶ W) : map i (φ ≫ ψ) = map i φ ≫ map i ψ := by
  ext T s
  apply Over.OverMorphism.ext
  change s.left ≫ (φ.left ≫ ψ.left) = (s.left ≫ φ.left) ≫ ψ.left
  exact (Category.assoc _ _ _).symm

/-- Restriction commutes with the action of every map `U ⟶ V`. -/
theorem map_restrict (i : X ⟶ Y) {U V : spacesEtaleSite X} (φ : U ⟶ V)
    {T T' : Over Y} (f : T ⟶ T') (s : (presheaf i U).obj (op T')) :
    (map i φ).app (op T) (restrict i U f s) =
      restrict i V f ((map i φ).app (op T') s) := by
  change ((Over.pullback i).map f ≫ s) ≫ Over.homMk φ.left φ.w =
    (Over.pullback i).map f ≫ (s ≫ Over.homMk φ.left φ.w)
  exact Category.assoc _ _ _

/-- Functoriality in the original étale object, with the fixed carriers above. -/
def presheafFunctor (i : X ⟶ Y) :
    spacesEtaleSite X ⥤ ((Over Y)ᵒᵖ ⥤ Type (u + 1)) where
  obj := presheaf i
  map := map i
  map_id := map_id i
  map_comp := map_comp i

/-- Big étale representables satisfy descent: étale covers are fpqc covers,
and representable presheaves satisfy fpqc descent. -/
theorem bigEtale_subcanonical :
    (etaleTopology : GrothendieckTopology (AlgebraicSpace S)).Subcanonical := by
  letI : ((fpqcPrecoverage S).toGrothendieck).Subcanonical :=
    GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ (fun B => by
      apply (Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange _).mpr
      intro T R hR
      obtain ⟨𝒰, h𝒰, rfl⟩ := hR
      exact FpqcCovering.isSheafFor_yoneda h𝒰 B)
  apply GrothendieckTopology.Subcanonical.of_le
    (K := (fpqcPrecoverage S).toGrothendieck)
  apply Precoverage.toGrothendieck_mono
  intro T R hR
  obtain ⟨I, W, f, rfl⟩ := R.exists_eq_ofArrows
  exact (ofArrows_mem_fpqcPrecoverage_iff f).mpr
    (fpqcCovering_of_mem_etalePrecoverage hR)

/-- Étale descent for the fixed relative sections on the big slice site.
This is a property of the specified presheaf, not a representability certificate
used to select any of its objects or maps. -/
theorem presheaf_isSheaf (i : X ⟶ Y) (U : spacesEtaleSite X) :
    Presheaf.IsSheaf (overEtaleTopology Y) (presheaf i U) := by
  letI : (etaleTopology : GrothendieckTopology (AlgebraicSpace S)).Subcanonical :=
    bigEtale_subcanonical
  apply (Over.pullback i).op_comp_isSheaf_of_isSheaf
    (overEtaleTopology Y) (overEtaleTopology X)
  exact ((overEtaleTopology X).yoneda.obj (Over.mk U.hom)).property

/-- The relative section sheaf has exactly the fixed presheaf as its carrier. -/
def sheaf (i : X ⟶ Y) (U : spacesEtaleSite X) :
    Sheaf (overEtaleTopology Y) (Type (u + 1)) :=
  ⟨presheaf i U, presheaf_isSheaf i U⟩

@[simp]
theorem sheaf_obj (i : X ⟶ Y) (U : spacesEtaleSite X) :
    (sheaf i U).obj = presheaf i U := rfl

/-- Postcomposition also gives the functor on the fixed relative sheaves. -/
def sheafFunctor (i : X ⟶ Y) :
    spacesEtaleSite X ⥤ Sheaf (overEtaleTopology Y) (Type (u + 1)) :=
  ObjectProperty.lift _ (presheafFunctor i) (presheaf_isSheaf i)

@[simp]
theorem sheafFunctor_obj (i : X ⟶ Y) (U : spacesEtaleSite X) :
    (sheafFunctor i).obj U = sheaf i U := rfl

@[simp]
theorem sheafFunctor_map_hom (i : X ⟶ Y) {U V : spacesEtaleSite X} (φ : U ⟶ V) :
    ((sheafFunctor i).map φ).hom = map i φ := rfl

/-- Fixed sections on the spaces-étale site, before any extension is realized. -/
def spacesPresheaf (i : X ⟶ Y) (U : spacesEtaleSite X) :
    (spacesEtaleSite Y)ᵒᵖ ⥤ Type (u + 1) :=
  (spacesEtalePullback i).op ⋙ yoneda.obj U

/-- The same relative-section specification on an étale test object. -/
def spacesSectionEquiv (i : X ⟶ Y) (U : spacesEtaleSite X)
    (T : spacesEtaleSite Y) :
    (spacesPresheaf i U).obj (op T) ≃
      {s : pullback T.hom i ⟶ U.left // s ≫ U.hom = pullback.snd T.hom i} where
  toFun s := ⟨s.left, s.w⟩
  invFun s := MorphismProperty.Over.homMk s.val s.property
  left_inv s := MorphismProperty.Over.Hom.ext rfl
  right_inv s := by rfl

/-- On the spaces-étale site sheafness follows from subcanonicality and
continuity of the actual base-change functor, without topological invariance. -/
theorem spacesPresheaf_isSheaf (i : X ⟶ Y) (U : spacesEtaleSite X) :
    Presheaf.IsSheaf (spacesEtaleTopology Y) (spacesPresheaf i U) := by
  apply (spacesEtalePullback i).op_comp_isSheaf_of_isSheaf
    (spacesEtaleTopology Y) (spacesEtaleTopology X)
  exact ((spacesEtaleTopology X).yoneda.obj U).property

/-- The fixed spaces-étale section sheaf. -/
def spacesSheaf (i : X ⟶ Y) (U : spacesEtaleSite X) :
    Sheaf (spacesEtaleTopology Y) (Type (u + 1)) :=
  ⟨spacesPresheaf i U, spacesPresheaf_isSheaf i U⟩

/-- A general arrow of étale objects acts on the spaces-étale section sheaves. -/
def spacesSheafFunctor (i : X ⟶ Y) :
    spacesEtaleSite X ⥤ Sheaf (spacesEtaleTopology Y) (Type (u + 1)) :=
  (spacesEtaleTopology X).yoneda ⋙
    (spacesEtalePullback i).sheafPushforwardContinuous (Type (u + 1))
      (spacesEtaleTopology Y) (spacesEtaleTopology X)

/-- The sheaf functor retains the specified carrier. -/
theorem spacesSheafFunctor_obj (i : X ⟶ Y) (U : spacesEtaleSite X) :
    (spacesSheafFunctor i).obj U = spacesSheaf i U := rfl

/-- Both directions between the two fixed section presheaves keep the actual
underlying map; in particular this is not an arbitrary identification of lifts. -/
def spacesRestrictionIso (i : X ⟶ Y) (U : spacesEtaleSite X) :
    (MorphismProperty.Over.forget (@Etale S) ⊤ Y).op ⋙ presheaf i U ≅
      spacesPresheaf i U :=
  NatIso.ofComponents (fun T =>
    { hom := TypeCat.ofHom (fun s => MorphismProperty.Over.homMk s.left s.w)
      inv := TypeCat.ofHom (fun s => Over.homMk s.left s.w)
      hom_inv_id := by ext s; rfl
      inv_hom_id := by ext s; rfl }) (by
        intro T T' f
        ext s
        rfl)

/-- Restriction in the spaces-étale version is the base-changed arrow followed
by the original section. -/
theorem spacesPresheaf_map_left (i : X ⟶ Y) (U : spacesEtaleSite X)
    {T T' : spacesEtaleSite Y} (f : T ⟶ T')
    (s : (spacesPresheaf i U).obj (op T')) :
    ((spacesPresheaf i U).map f.op s).left =
      ((spacesEtalePullback i).map f).left ≫ s.left := rfl

/-- The spaces-étale sheaf functor acts by postcomposition. -/
theorem spacesSheafFunctor_map_left (i : X ⟶ Y) {U V : spacesEtaleSite X}
    (φ : U ⟶ V) (T : spacesEtaleSite Y)
    (s : (spacesPresheaf i U).obj (op T)) :
    (((spacesSheafFunctor i).map φ).hom.app (op T) s).left =
      s.left ≫ φ.left := rfl

/-- The specified natural comparison on every scheme test. The universe lift
only embeds the already fixed small carrier into the large target universe. -/
def smallComparison (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X) :
    Small.presheaf i U ⋙ uliftFunctor.{u + 1, u} ≅
      (Small.testToOver Y).op ⋙ presheaf i U :=
  NatIso.ofComponents (fun T =>
    { hom := TypeCat.ofHom (fun s => Small.sectionsEquiv i U T.unop s.down)
      inv := TypeCat.ofHom (fun s => ULift.up ((Small.sectionsEquiv i U T.unop).symm s))
      hom_inv_id := by ext s; cases s; simp
      inv_hom_id := by ext s; simp }) (by
        intro T T' f
        ext s
        exact Small.sectionsEquiv_restrict i U f.unop s.down)

/-- The forward comparison is the specified closed-fibre section map. -/
@[simp]
theorem smallComparison_app (i : X ⟶ Y) [IsClosedImmersion i]
    (U : spacesEtaleSite X) (T : Small.Test Y) (s : Small.Sections i U T) :
    (smallComparison i U).hom.app (op T) (ULift.up s) =
      Small.sectionsEquiv i U T s := rfl

end AlgebraicGeometry.AlgebraicSpace.ThickeningSections
