module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.Topology.Opens.Inclusion
public import ReasLib.Topology.Category.TopCat.DiagramOpens
public import ReasLib.Topology.Category.TopCat.DiagramOpens.SimplicialMap
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Constant
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Injective
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Open preimage of an augmentation

The simplicial space `Y ×_X V` obtained by pulling an open of the augmented space back
along an augmentation, together with its open immersion into `Y` and restriction of
abelian sheaves to the Zariski site of the preimage.
-/

-- Private declaration justification (module visibility): retain private implementation
-- names while allowing the exposed constructions to use their bodies.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open TopCat.Opens.Subspace

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

/-- Simplicial structure maps preserve the inverse image of an augmentation open. -/
private theorem augmentationPreimage_mapsTo (V : Opens X)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    Set.MapsTo (Y.map f).hom ((Opens.map (a.app n)).obj V)
      ((Opens.map (a.app m)).obj V) := by
  intro y hy
  change (Y.map f ≫ a.app m).hom y ∈ V
  rw [a.naturality f]
  exact hy

/-- The map between open preimage subspaces induced by a simplicial structure map. -/
private def augmentationPreimageMap (V : Opens X)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    TopCat.Opens.Subspace.space ((Opens.map (a.app n)).obj V) ⟶
      TopCat.Opens.Subspace.space ((Opens.map (a.app m)).obj V) :=
  (DiagramOpens.toTopCat Y).map
    (DiagramOpens.homMk f (augmentationPreimage_mapsTo a V f) :
      DiagramOpens.ofOpens Y n ((Opens.map (a.app n)).obj V) ⟶
        DiagramOpens.ofOpens Y m ((Opens.map (a.app m)).obj V))

/-- The induced map on an open preimage preserves identity morphisms. -/
private theorem augmentationPreimage_map_id (V : Opens X) (n : SimplexCategoryᵒᵖ) :
    augmentationPreimageMap a V (𝟙 n) = 𝟙 _ := by
  ext x
  apply Subtype.ext
  change (Y.map (𝟙 n)).hom x.val = x.val
  rw [Y.map_id]
  rfl

/-- The induced maps on open preimages preserve composition. -/
private theorem augmentationPreimage_map_comp (V : Opens X)
    {n m k : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : m ⟶ k) :
    augmentationPreimageMap a V (f ≫ g) =
      augmentationPreimageMap a V f ≫ augmentationPreimageMap a V g := by
  ext x
  apply Subtype.ext
  change (Y.map (f ≫ g)).hom x.val =
    (Y.map g).hom ((Y.map f).hom x.val)
  rw [Y.map_comp]
  rfl

/-- The simplicial space `Y ×_X V` whose degree-`n` space is the open subspace
`a.app n ⁻¹ V ⊆ Y.obj n`. -/
def augmentationPreimage (V : Opens X) : SimplicialObject TopCat.{u} where
  obj n := TopCat.Opens.Subspace.space ((Opens.map (a.app n)).obj V)
  map f := augmentationPreimageMap a V f
  map_id := augmentationPreimage_map_id a V
  map_comp := augmentationPreimage_map_comp a V

/-- Degree-`n` evaluation of `augmentationPreimage a V` is the open subspace
`(Opens.map (a.app n)).obj V`. -/
theorem augmentationPreimage_obj (V : Opens X) (n : SimplexCategoryᵒᵖ) :
    (augmentationPreimage a V).obj n =
      TopCat.Opens.Subspace.space ((Opens.map (a.app n)).obj V) :=
  rfl

/-- The open-subspace inclusions commute with the simplicial structure maps. -/
private theorem augmentationPreimageι_naturality (V : Opens X)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (augmentationPreimage a V).map f ≫
        TopCat.Opens.Subspace.inclusion ((Opens.map (a.app m)).obj V) =
      TopCat.Opens.Subspace.inclusion ((Opens.map (a.app n)).obj V) ≫ Y.map f := by
  ext x
  rfl

/-- The open immersion of simplicial spaces `Y ×_X V ⟶ Y`. -/
def augmentationPreimageι (V : Opens X) :
    augmentationPreimage a V ⟶ Y where
  app n := TopCat.Opens.Subspace.inclusion ((Opens.map (a.app n)).obj V)
  naturality := fun _ _ f ↦ augmentationPreimageι_naturality a V f

/-- The degree-`n` component of `augmentationPreimageι a V` is the open-subspace inclusion. -/
theorem augmentationPreimageι_app (V : Opens X) (n : SimplexCategoryᵒᵖ) :
    (augmentationPreimageι a V).app n =
      TopCat.Opens.Subspace.inclusion ((Opens.map (a.app n)).obj V) :=
  rfl

/-- Inclusions between nested open preimages commute with simplicial structure maps. -/
private theorem augmentationPreimageιOfLE_naturality {V W : Opens X} (h : V ≤ W)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (augmentationPreimage a V).map f ≫
        TopCat.Opens.Subspace.homOfLE (leOfHom ((Opens.map (a.app m)).map (homOfLE h))) =
      TopCat.Opens.Subspace.homOfLE (leOfHom ((Opens.map (a.app n)).map (homOfLE h))) ≫
        (augmentationPreimage a W).map f := by
  ext x
  apply Subtype.ext
  rfl

/-- The morphism of simplicial spaces `Y ×_X V ⟶ Y ×_X W` induced by `V ≤ W`. -/
def augmentationPreimageιOfLE {V W : Opens X} (h : V ≤ W) :
    augmentationPreimage a V ⟶ augmentationPreimage a W where
  app n :=
    TopCat.Opens.Subspace.homOfLE (leOfHom ((Opens.map (a.app n)).map (homOfLE h)))
  naturality := fun _ _ f ↦ augmentationPreimageιOfLE_naturality a h f

/-- The degree-`n` component of `augmentationPreimageιOfLE` is the nested open-subspace map. -/
theorem augmentationPreimageιOfLE_app {V W : Opens X} (h : V ≤ W) (n : SimplexCategoryᵒᵖ) :
    (augmentationPreimageιOfLE a h).app n =
      TopCat.Opens.Subspace.homOfLE (leOfHom ((Opens.map (a.app n)).map (homOfLE h))) :=
  rfl

/-- An open in a preimage subspace, viewed as an open of the ambient simplicial space. -/
private abbrev augmentationPreimageSiteιObj (V : Opens X)
    (U : zariskiSite (augmentationPreimage a V)) : zariskiSite Y :=
  DiagramOpens.ofOpens Y U.base
    ((((Opens.map (a.app U.base)).obj V).isOpenEmbedding.functor).obj U.opens)

/-- A morphism of preimage opens maps their ambient open images into one another. -/
private theorem augmentationPreimageSiteι_mapsTo (V : Opens X)
    {U W : zariskiSite (augmentationPreimage a V)} (f : U ⟶ W) :
    Set.MapsTo (Y.map f.base).hom
      (augmentationPreimageSiteιObj a V U).opens.carrier
      (augmentationPreimageSiteιObj a V W).opens.carrier := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨((augmentationPreimage a V).map f.base).hom x, f.mapsTo hx, rfl⟩

/-- The ambient morphism induced by a morphism of preimage opens. -/
private def augmentationPreimageSiteιMap (V : Opens X)
    {U W : zariskiSite (augmentationPreimage a V)} (f : U ⟶ W) :
    augmentationPreimageSiteιObj a V U ⟶ augmentationPreimageSiteιObj a V W :=
  DiagramOpens.homMk f.base (augmentationPreimageSiteι_mapsTo a V f)

/-- Viewing preimage opens as ambient opens preserves identities. -/
private theorem augmentationPreimageSiteι_map_id (V : Opens X)
    (U : zariskiSite (augmentationPreimage a V)) :
    augmentationPreimageSiteιMap a V (𝟙 U) = 𝟙 _ := by
  apply DiagramOpens.Hom.ext
  rfl

/-- Viewing preimage opens as ambient opens preserves composition. -/
private theorem augmentationPreimageSiteι_map_comp (V : Opens X)
    {U W T : zariskiSite (augmentationPreimage a V)} (f : U ⟶ W) (g : W ⟶ T) :
    augmentationPreimageSiteιMap a V (f ≫ g) =
      augmentationPreimageSiteιMap a V f ≫ augmentationPreimageSiteιMap a V g := by
  apply DiagramOpens.Hom.ext
  rfl

/-- The functor sending an open of `Y ×_X V` to the same open viewed in `Y_Zar`. -/
def augmentationPreimageSiteι (V : Opens X) :
    zariskiSite (augmentationPreimage a V) ⥤ zariskiSite Y where
  obj := augmentationPreimageSiteιObj a V
  map f := augmentationPreimageSiteιMap a V f
  map_id := augmentationPreimageSiteι_map_id a V
  map_comp := augmentationPreimageSiteι_map_comp a V

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the site inclusion of opens of `Y ×_X V` into `Y_Zar`. -/
instance augmentationPreimageSiteι_isContinuous (V : Opens X) :
    (augmentationPreimageSiteι a V).IsContinuous
      (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y) :=
  by
    letI : (augmentationPreimageSiteι a V).Faithful := ⟨by
      intro U T f g hfg
      apply DiagramOpens.Hom.ext
      exact congrArg (fun k ↦ k.base) hfg⟩
    letI : (augmentationPreimageSiteι a V).Full := ⟨by
      intro U T f
      refine ⟨DiagramOpens.homMk f.base ?_, ?_⟩
      · intro x hx
        obtain ⟨z, hz, heq⟩ := f.mapsTo ⟨x, hx, rfl⟩
        have hzx : z = ((augmentationPreimage a V).map f.base).hom x :=
          Subtype.ext heq
        exact hzx ▸ hz
      · apply DiagramOpens.Hom.ext
        rfl⟩
    apply Functor.isContinuous_of_coverPreserving
    · apply compatiblePreservingOfDownwardsClosed (zariskiTopology Y)
        (augmentationPreimageSiteι a V)
      intro U T f
      have hT : T.opens ≤ (Opens.map (a.app T.base)).obj V := by
        intro x hx
        obtain ⟨z, hz, heq⟩ := f.mapsTo hx
        have hzV : (Y.map f.base ≫ a.app U.base).hom x ∈ V := by
          change (a.app U.base).hom ((Y.map f.base).hom x) ∈ V
          rw [← heq]
          exact z.property
        have hpoint : (Y.map f.base ≫ a.app U.base).hom x = (a.app T.base).hom x :=
          congrArg (fun k : Y.obj T.base ⟶ X ↦ k.hom x) (a.naturality f.base)
        exact (congrArg (fun y : X ↦ y ∈ V) hpoint).mp hzV
      let P := DiagramOpens.ofOpens (augmentationPreimage a V) T.base
        ((Opens.map (TopCat.Opens.Subspace.inclusion
          ((Opens.map (a.app T.base)).obj V))).obj T.opens)
      have hopen : (((Opens.map (a.app T.base)).obj V).isOpenEmbedding.functor.obj
          ((Opens.map (TopCat.Opens.Subspace.inclusion
            ((Opens.map (a.app T.base)).obj V))).obj T.opens)) = T.opens := by
        apply Opens.ext
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hx
          exact ⟨⟨x, hT hx⟩, hx, rfl⟩
      refine ⟨P, CategoryTheory.eqToIso ?_⟩
      exact (congrArg (DiagramOpens.ofOpens Y T.base) hopen).trans (by cases T; rfl)
    · constructor
      intro U S hS
      apply (DiagramOpens.mem_topology_iff _ _ _).2
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨O, hO, hSO, hyO⟩ := (DiagramOpens.mem_topology_iff _ _ _).1 hS y hy
      let hO' : (((Opens.map (a.app U.base)).obj V).isOpenEmbedding.functor.obj O) ≤
          ((augmentationPreimageSiteι a V).obj U).opens := Set.image_mono hO
      refine ⟨_, hO', ?_, ⟨y, hyO, rfl⟩⟩
      have heq : DiagramOpens.homOfLE hO' =
          (augmentationPreimageSiteι a V).map (DiagramOpens.homOfLE hO) := by
        apply DiagramOpens.Hom.ext
        rfl
      exact heq.symm ▸ Sieve.image_mem_functorPushforward (augmentationPreimageSiteι a V) S hSO

/-- Restriction of abelian sheaves from `Y_Zar` to `(Y ×_X V)_Zar`, as continuous
precomposition along the site inclusion of opens of the preimage. -/
abbrev restrictAugmentationPreimage (V : Opens X) :
    Sheaf (zariskiTopology Y) AddCommGrpCat.{u} ⥤
      Sheaf (zariskiTopology (augmentationPreimage a V)) AddCommGrpCat.{u} :=
  (augmentationPreimageSiteι a V).sheafPushforwardContinuous AddCommGrpCat.{u}
    (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y)

/-- Restriction to `(Y ×_X V)_Zar` is continuous sheaf pushforward along
`augmentationPreimageSiteι a V`. -/
theorem restrictAugmentationPreimage_obj (V : Opens X)
    (F : Sheaf (zariskiTopology Y) AddCommGrpCat.{u}) :
    (restrictAugmentationPreimage a V).obj F =
      ((augmentationPreimageSiteι a V).sheafPushforwardContinuous AddCommGrpCat.{u}
        (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y)).obj F :=
  rfl

/-- An open in a smaller preimage, viewed as an open in a larger preimage. -/
private abbrev augmentationPreimageSiteMapOfLEObj {V W : Opens X} (h : V ≤ W)
    (U : zariskiSite (augmentationPreimage a V)) : zariskiSite (augmentationPreimage a W) :=
  DiagramOpens.ofOpens (augmentationPreimage a W) U.base
    ((homOfLE_isOpenEmbedding
        (leOfHom ((Opens.map (a.app U.base)).map (homOfLE h)))).functor.obj U.opens)

/-- A morphism of smaller preimage opens preserves their images in a larger preimage. -/
private theorem augmentationPreimageSiteMapOfLE_mapsTo {V W : Opens X} (h : V ≤ W)
    {U T : zariskiSite (augmentationPreimage a V)} (f : U ⟶ T) :
    Set.MapsTo ((augmentationPreimage a W).map f.base).hom
      (augmentationPreimageSiteMapOfLEObj a h U).opens.carrier
      (augmentationPreimageSiteMapOfLEObj a h T).opens.carrier := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨((augmentationPreimage a V).map f.base).hom x, f.mapsTo hx, ?_⟩
  apply Subtype.ext
  rfl

/-- The morphism on opens induced by inclusion of nested preimages. -/
private def augmentationPreimageSiteMapOfLEMap {V W : Opens X} (h : V ≤ W)
    {U T : zariskiSite (augmentationPreimage a V)} (f : U ⟶ T) :
    augmentationPreimageSiteMapOfLEObj a h U ⟶ augmentationPreimageSiteMapOfLEObj a h T :=
  DiagramOpens.homMk f.base (augmentationPreimageSiteMapOfLE_mapsTo a h f)

/-- Inclusion of nested preimage sites preserves identities. -/
private theorem augmentationPreimageSiteMapOfLE_map_id {V W : Opens X} (h : V ≤ W)
    (U : zariskiSite (augmentationPreimage a V)) :
    augmentationPreimageSiteMapOfLEMap a h (𝟙 U) = 𝟙 _ := by
  apply DiagramOpens.Hom.ext
  rfl

/-- Inclusion of nested preimage sites preserves composition. -/
private theorem augmentationPreimageSiteMapOfLE_map_comp {V W : Opens X} (h : V ≤ W)
    {U T S : zariskiSite (augmentationPreimage a V)} (f : U ⟶ T) (g : T ⟶ S) :
    augmentationPreimageSiteMapOfLEMap a h (f ≫ g) =
      augmentationPreimageSiteMapOfLEMap a h f ≫ augmentationPreimageSiteMapOfLEMap a h g := by
  apply DiagramOpens.Hom.ext
  rfl

/-- The functor sending an open of `Y ×_X V` to the same open viewed in `(Y ×_X W)_Zar`,
for `V ≤ W`. -/
def augmentationPreimageSiteMapOfLE {V W : Opens X} (h : V ≤ W) :
    zariskiSite (augmentationPreimage a V) ⥤ zariskiSite (augmentationPreimage a W) where
  obj := augmentationPreimageSiteMapOfLEObj a h
  map f := augmentationPreimageSiteMapOfLEMap a h f
  map_id := augmentationPreimageSiteMapOfLE_map_id a h
  map_comp := augmentationPreimageSiteMapOfLE_map_comp a h

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the site inclusion `(Y ×_X V)_Zar ⥤ (Y ×_X W)_Zar` for `V ≤ W`. -/
instance augmentationPreimageSiteMapOfLE_isContinuous {V W : Opens X} (h : V ≤ W) :
    (augmentationPreimageSiteMapOfLE a h).IsContinuous
      (zariskiTopology (augmentationPreimage a V))
      (zariskiTopology (augmentationPreimage a W)) :=
  by
    let F := augmentationPreimageSiteι a V ⋙ zariskiMap (augmentationPreimageι a W)
    letI : F.IsContinuous (zariskiTopology (augmentationPreimage a V))
        (zariskiTopology (augmentationPreimage a W)) :=
      Functor.isContinuous_comp _ _ _ (zariskiTopology Y) _
    let e : F ≅ augmentationPreimageSiteMapOfLE a h :=
      NatIso.ofComponents (fun U ↦
        { hom := DiagramOpens.homOfLE (by
            rintro w ⟨v, hv, heq⟩
            exact ⟨v, hv, Subtype.ext heq⟩)
          inv := DiagramOpens.homOfLE (by
            rintro w ⟨v, hv, rfl⟩
            exact ⟨v, hv, rfl⟩)
          hom_inv_id := by
            apply DiagramOpens.Hom.ext
            change 𝟙 U.base ≫ 𝟙 U.base = 𝟙 U.base
            simp
          inv_hom_id := by
            apply DiagramOpens.Hom.ext
            change 𝟙 U.base ≫ 𝟙 U.base = 𝟙 U.base
            simp }) (by
        intro U T f
        apply DiagramOpens.Hom.ext
        change f.base ≫ 𝟙 T.base = 𝟙 U.base ≫ f.base
        simp)
    exact Functor.isContinuous_of_iso e _ _

set_option backward.isDefEq.respectTransparency false in
/-- Cocontinuity of the site inclusion `(Y ×_X V)_Zar ⥤ (Y ×_X W)_Zar` for `V ≤ W`. -/
instance augmentationPreimageSiteMapOfLE_isCocontinuous {V W : Opens X} (h : V ≤ W) :
    (augmentationPreimageSiteMapOfLE a h).IsCocontinuous
      (zariskiTopology (augmentationPreimage a V))
      (zariskiTopology (augmentationPreimage a W)) :=
  by
    constructor
    intro U S hS
    apply (DiagramOpens.mem_topology_iff _ _ _).2
    intro x hx
    let j := TopCat.Opens.Subspace.homOfLE
      (leOfHom ((Opens.map (a.app U.base)).map (homOfLE h)))
    obtain ⟨O, hO, hSO, hxO⟩ := (DiagramOpens.mem_topology_iff _ _ _).1 hS
      (j.hom x) ⟨x, hx, rfl⟩
    let P : Opens ((augmentationPreimage a V).obj U.base) := (Opens.map j).obj O
    have hP : P ≤ U.opens := by
      intro y hy
      obtain ⟨z, hz, heq⟩ := hO hy
      have hzy : z = y := by
        apply Subtype.ext
        exact congrArg (fun t : (augmentationPreimage a W).obj U.base ↦ t.val) heq
      exact hzy ▸ hz
    let q : (augmentationPreimageSiteMapOfLE a h).obj
        (DiagramOpens.ofOpens (augmentationPreimage a V) U.base P) ⟶
        DiagramOpens.ofOpens (augmentationPreimage a W) U.base O :=
      DiagramOpens.homOfLE (by
        rintro y ⟨z, hz, rfl⟩
        exact hz)
    refine ⟨P, hP, ?_, hxO⟩
    change S ((augmentationPreimageSiteMapOfLE a h).map (DiagramOpens.homOfLE hP))
    have heq : (augmentationPreimageSiteMapOfLE a h).map (DiagramOpens.homOfLE hP) =
        q ≫ DiagramOpens.homOfLE hO := by
      apply DiagramOpens.Hom.ext
      change 𝟙 U.base = 𝟙 U.base ≫ 𝟙 U.base
      simp
    exact heq.symm ▸ S.downward_closed hSO q

/-- Restriction of abelian sheaves from `(Y ×_X W)_Zar` to `(Y ×_X V)_Zar` along `V ≤ W`. -/
abbrev restrictAugmentationPreimageOfLE {V W : Opens X} (h : V ≤ W) :
    Sheaf (zariskiTopology (augmentationPreimage a W)) AddCommGrpCat.{u} ⥤
      Sheaf (zariskiTopology (augmentationPreimage a V)) AddCommGrpCat.{u} :=
  (augmentationPreimageSiteMapOfLE a h).sheafPushforwardContinuous AddCommGrpCat.{u}
    (zariskiTopology (augmentationPreimage a V))
    (zariskiTopology (augmentationPreimage a W))

/-- Restriction along `V ≤ W` preserves finite limits. -/
instance restrictAugmentationPreimageOfLE_preservesFiniteLimits {V W : Opens X} (h : V ≤ W) :
    PreservesFiniteLimits (restrictAugmentationPreimageOfLE a h) := by
  infer_instance

/-- Restriction along `V ≤ W` preserves finite colimits. -/
instance restrictAugmentationPreimageOfLE_preservesFiniteColimits {V W : Opens X} (h : V ≤ W) :
    PreservesFiniteColimits (restrictAugmentationPreimageOfLE a h) :=
  by
    letI := ((augmentationPreimageSiteMapOfLE a h).sheafAdjunctionCocontinuous
      AddCommGrpCat.{u} (zariskiTopology (augmentationPreimage a V))
      (zariskiTopology (augmentationPreimage a W))).isLeftAdjoint
    infer_instance

/-- Continuity of the composite site functor through `(Y ×_X W)_Zar`. -/
instance augmentationPreimageSiteι_le_comp_isContinuous {V W : Opens X} (h : V ≤ W) :
    (augmentationPreimageSiteMapOfLE a h ⋙ augmentationPreimageSiteι a W).IsContinuous
      (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y) :=
  Functor.isContinuous_comp (augmentationPreimageSiteMapOfLE a h)
    (augmentationPreimageSiteι a W) (zariskiTopology (augmentationPreimage a V))
    (zariskiTopology (augmentationPreimage a W)) (zariskiTopology Y)

/-- The identity stage map preserves the open images along nested preimage inclusions. -/
private theorem augmentationPreimageSiteι_leNatTrans_mapsTo {V W : Opens X} (h : V ≤ W)
    (U : zariskiSite (augmentationPreimage a V)) :
    Set.MapsTo (Y.map (𝟙 U.base)).hom
      ((augmentationPreimageSiteι a V).obj U).opens.carrier
      ((augmentationPreimageSiteMapOfLE a h ⋙ augmentationPreimageSiteι a W).obj U).opens.carrier := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨TopCat.Opens.Subspace.homOfLE
    (leOfHom ((Opens.map (a.app U.base)).map (homOfLE h))) x, ⟨x, hx, rfl⟩, ?_⟩
  change x.val = (Y.map (𝟙 U.base)).hom x.val
  rw [Y.map_id]
  rfl

/-- The identity stage comparison arrow between the two ambient open images. -/
private def augmentationPreimageSiteι_leNatTransApp {V W : Opens X} (h : V ≤ W)
    (U : zariskiSite (augmentationPreimage a V)) :
    (augmentationPreimageSiteι a V).obj U ⟶
      (augmentationPreimageSiteMapOfLE a h ⋙ augmentationPreimageSiteι a W).obj U :=
  DiagramOpens.homMk (𝟙 U.base) (augmentationPreimageSiteι_leNatTrans_mapsTo a h U)

/-- The identity stage comparison commutes with morphisms of preimage opens. -/
private theorem augmentationPreimageSiteι_leNatTrans_naturality {V W : Opens X} (h : V ≤ W)
    {U T : zariskiSite (augmentationPreimage a V)} (f : U ⟶ T) :
    (augmentationPreimageSiteι a V).map f ≫ augmentationPreimageSiteι_leNatTransApp a h T =
      augmentationPreimageSiteι_leNatTransApp a h U ≫
        (augmentationPreimageSiteMapOfLE a h ⋙ augmentationPreimageSiteι a W).map f := by
  apply DiagramOpens.Hom.ext
  change f.base ≫ 𝟙 T.base = 𝟙 U.base ≫ f.base
  simp

/-- Identity-stage comparison from the site inclusion of `Y ×_X V` into `Y_Zar` to the
composite through `(Y ×_X W)_Zar`. -/
def augmentationPreimageSiteι_leNatTrans {V W : Opens X} (h : V ≤ W) :
    augmentationPreimageSiteι a V ⟶
      augmentationPreimageSiteMapOfLE a h ⋙ augmentationPreimageSiteι a W where
  app := augmentationPreimageSiteι_leNatTransApp a h
  naturality := fun _ _ f ↦ augmentationPreimageSiteι_leNatTrans_naturality a h f

/-- The identity-stage comparison of restrictions of an ambient sheaf along `V ≤ W`. -/
def restrictAugmentationPreimage_leHom {V W : Opens X} (h : V ≤ W)
    (F : Sheaf (zariskiTopology Y) AddCommGrpCat.{u}) :
    (restrictAugmentationPreimageOfLE a h).obj ((restrictAugmentationPreimage a W).obj F) ⟶
      (restrictAugmentationPreimage a V).obj F :=
  (sheafPushforwardContinuousNatTrans (augmentationPreimageSiteι_leNatTrans a h)
      AddCommGrpCat.{u} (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y)).app F

set_option backward.isDefEq.respectTransparency false in
/-- Open covers of an ambient preimage open pull back to open covers. -/
private theorem augmentationPreimageSiteι_isCocontinuous (V : Opens X) :
    (augmentationPreimageSiteι a V).IsCocontinuous
      (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y) := by
  constructor
  intro U S hS
  apply (DiagramOpens.mem_topology_iff _ _ _).2
  intro x hx
  let j := TopCat.Opens.Subspace.inclusion ((Opens.map (a.app U.base)).obj V)
  obtain ⟨O, hO, hSO, hxO⟩ := (DiagramOpens.mem_topology_iff _ _ _).1 hS
    (j.hom x) ⟨x, hx, rfl⟩
  let P : Opens ((augmentationPreimage a V).obj U.base) := (Opens.map j).obj O
  have hP : P ≤ U.opens := by
    intro y hy
    obtain ⟨z, hz, heq⟩ := hO hy
    have hzy : z = y := Subtype.ext heq
    exact hzy ▸ hz
  let q : (augmentationPreimageSiteι a V).obj
      (DiagramOpens.ofOpens (augmentationPreimage a V) U.base P) ⟶
      DiagramOpens.ofOpens Y U.base O :=
    DiagramOpens.homOfLE (by
      rintro y ⟨z, hz, rfl⟩
      exact hz)
  refine ⟨P, hP, ?_, hxO⟩
  change S ((augmentationPreimageSiteι a V).map (DiagramOpens.homOfLE hP))
  have heq : (augmentationPreimageSiteι a V).map (DiagramOpens.homOfLE hP) =
      q ≫ DiagramOpens.homOfLE hO := by
    apply DiagramOpens.Hom.ext
    change 𝟙 U.base = 𝟙 U.base ≫ 𝟙 U.base
    simp
  exact heq.symm ▸ S.downward_closed hSO q

set_option backward.isDefEq.respectTransparency false in
/-- Left Kan extension along a fully faithful sieve inclusion preserves monomorphisms:
on its image the unit is invertible, and off its image the comma diagram is empty. -/
private theorem augmentationPreimage_sieveLan_preservesMonomorphisms
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) [F.Full] [F.Faithful]
    (hdown : ∀ (P : C) (T : D), (T ⟶ F.obj P) → ∃ Q, Nonempty (F.obj Q ≅ T)) :
    (F.op.lan : (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤
      (Dᵒᵖ ⥤ AddCommGrpCat.{max u v})).PreservesMonomorphisms := by
  classical
  constructor
  intro A B f hf
  apply (NatTrans.mono_iff_mono_app _).2
  intro T
  by_cases h : ∃ P, Nonempty (F.obj P ≅ T.unop)
  · obtain ⟨P, ⟨e⟩⟩ := h
    have hm : Mono ((F.op.lan.map f).app (op (F.obj P))) := by
      let ηA := (F.op.lanUnit.app A).app (op P)
      let ηB := (F.op.lanUnit.app B).app (op P)
      have heq : f.app (op P) ≫ ηB = ηA ≫ (F.op.lan.map f).app (op (F.obj P)) :=
        congr_app (F.op.lanUnit.naturality f) (op P)
      have heq' : (F.op.lan.map f).app (op (F.obj P)) ≫ inv ηB =
          inv ηA ≫ f.app (op P) := by
        simpa [Category.assoc] using
          congrArg (fun k => inv ηA ≫ k ≫ inv ηB) heq.symm
      exact mono_of_mono_fac heq'
    exact mono_of_mono_fac ((F.op.lan.map f).naturality e.op.hom).symm
  · letI : IsEmpty (CostructuredArrow F.op T) :=
      ⟨fun S => h (hdown S.left.unop T.unop S.hom.unop)⟩
    have hi : IsInitial ((F.op.lan.obj A).obj T) :=
      ((isColimitEquivIsInitialOfIsEmpty AddCommGrpCat.{max u v}
        (colimit.cocone (CostructuredArrow.proj F.op T ⋙ A))).toFun
          (colimit.isColimit _)).ofIso
        (F.op.leftKanExtensionObjIsoColimit A T).symm
    exact hi.mono_from _

variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
variable [∀ V : Opens X,
    HasSheafify (zariskiTopology (augmentationPreimage a V)) AddCommGrpCat.{u}]

omit [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
    [∀ V : Opens X,
      HasSheafify (zariskiTopology (augmentationPreimage a V)) AddCommGrpCat.{u}] in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to `(Y ×_X V)_Zar` preserves injective objects. -/
instance restrictAugmentationPreimage_preservesInjectiveObjects (V : Opens X) :
    (restrictAugmentationPreimage a V).PreservesInjectiveObjects := by
  rename_i sheafifyAmbient sheafifyPreimages
  clear sheafifyAmbient sheafifyPreimages
  let F := augmentationPreimageSiteι a V
  letI : F.Faithful := ⟨by
    intro U T f g hfg
    apply DiagramOpens.Hom.ext
    exact congrArg (fun k ↦ k.base) hfg⟩
  letI : F.Full := ⟨by
    intro U T f
    refine ⟨DiagramOpens.homMk f.base ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, heq⟩ := f.mapsTo ⟨x, hx, rfl⟩
      have hzx : z = ((augmentationPreimage a V).map f.base).hom x :=
        Subtype.ext heq
      exact hzx ▸ hz
    · apply DiagramOpens.Hom.ext
      rfl⟩
  have hdown : ∀ (U : zariskiSite (augmentationPreimage a V)) (T : zariskiSite Y),
      (T ⟶ F.obj U) → ∃ P, Nonempty (F.obj P ≅ T) := by
    intro U T f
    have hT : T.opens ≤ (Opens.map (a.app T.base)).obj V := by
      intro x hx
      obtain ⟨z, hz, heq⟩ := f.mapsTo hx
      have hzV : (Y.map f.base ≫ a.app U.base).hom x ∈ V := by
        change (a.app U.base).hom ((Y.map f.base).hom x) ∈ V
        rw [← heq]
        exact z.property
      have hpoint : (Y.map f.base ≫ a.app U.base).hom x = (a.app T.base).hom x :=
        congrArg (fun k : Y.obj T.base ⟶ X ↦ k.hom x) (a.naturality f.base)
      exact (congrArg (fun y : X ↦ y ∈ V) hpoint).mp hzV
    let P := DiagramOpens.ofOpens (augmentationPreimage a V) T.base
      ((Opens.map (TopCat.Opens.Subspace.inclusion
        ((Opens.map (a.app T.base)).obj V))).obj T.opens)
    have hopen : (((Opens.map (a.app T.base)).obj V).isOpenEmbedding.functor.obj
        ((Opens.map (TopCat.Opens.Subspace.inclusion
          ((Opens.map (a.app T.base)).obj V))).obj T.opens)) = T.opens := by
      apply Opens.ext
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, hT hx⟩, hx, rfl⟩
    refine ⟨P, ⟨CategoryTheory.eqToIso ?_⟩⟩
    exact (congrArg (DiagramOpens.ofOpens Y T.base) hopen).trans (by cases T; rfl)
  letI := augmentationPreimage_sieveLan_preservesMonomorphisms F hdown
  letI : (Functor.sheafPullbackConstruction.sheafPullback F AddCommGrpCat.{u}
      (zariskiTopology (augmentationPreimage a V))
      (zariskiTopology Y)).PreservesMonomorphisms := by
    dsimp only [Functor.sheafPullbackConstruction.sheafPullback]
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F AddCommGrpCat.{u}
      (zariskiTopology (augmentationPreimage a V)) (zariskiTopology Y))

omit [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
    [∀ V : Opens X,
      HasSheafify (zariskiTopology (augmentationPreimage a V)) AddCommGrpCat.{u}] in
/-- Restriction to `(Y ×_X V)_Zar` preserves homology. -/
instance restrictAugmentationPreimage_preservesHomology (V : Opens X) :
    (restrictAugmentationPreimage a V).PreservesHomology :=
  by
    rename_i sheafifyAmbient sheafifyPreimages
    clear sheafifyAmbient sheafifyPreimages
    letI := augmentationPreimageSiteι_isCocontinuous a V
    letI := ((augmentationPreimageSiteι a V).sheafAdjunctionCocontinuous
      AddCommGrpCat.{u} (zariskiTopology (augmentationPreimage a V))
      (zariskiTopology Y)).isLeftAdjoint
    infer_instance

end CategoryTheory.SimplicialObject
