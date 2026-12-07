module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Change-of-base equivalence for algebraic spaces

A morphism `g : S ⟶ S'` induces an equivalence between algebraic spaces over `S` and
objects of `Over (ofOver (Over.mk g))`, i.e. algebraic spaces over `S'` equipped with a
morphism to `S` over `S'`. The forward functor is `j_!` together with the canonical
structure morphism; the inverse is the Type `u` fiber of that structure morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The triangle identity for the structure morphism of `T`, viewed over `S'`. -/
theorem structureIndex_w {S S' : Scheme.{u}} (g : S ⟶ S') (T : Over S) :
    T.hom ≫ (Over.mk g).hom = ((Over.map g).obj T).hom := by rfl

/-- The structure morphism of `T` over `S`, viewed as a morphism `j(T) ⟶ S` over `S'`. -/
def structureIndex {S S' : Scheme.{u}} (g : S ⟶ S') (T : Over S) :
    (Over.map g).obj T ⟶ Over.mk g :=
  Over.homMk T.hom (structureIndex_w g T)

/-- The underlying scheme morphism of `structureIndex g T` is `T.hom`. -/
@[simp]
theorem structureIndex_left {S S' : Scheme.{u}} (g : S ⟶ S') (T : Over S) :
    (structureIndex g T).left = T.hom := by rfl

/-- Viewing the index of `structureIndex g T` back over `S` recovers `T`. -/
theorem structureIndex_mk {S S' : Scheme.{u}} (g : S ⟶ S') (T : Over S) :
    Over.mk (structureIndex g T).left = T := by rfl

/-- The canonical structure morphism `j_! F ⟶ S` of algebraic spaces over `S'`, projecting
the coproduct index of `extendBasePresheaf`. -/
def extendBaseHom {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    extendBase g F ⟶ ofOver (Over.mk g) where
  app T' := ofHom fun σ ↦ σ.1
  naturality := by
    intro T U f
    rfl

/-- Evaluating `extendBaseHom g F` at `T'` returns the coproduct index. -/
theorem extendBaseHom_app {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T' : Over S'} (φ : T' ⟶ Over.mk g)
    (s : F.functorOfPoints.obj (op (Over.mk φ.left))) :
    (extendBaseHom g F).app (op T') ⟨φ, s⟩ = φ := by rfl

/-- A morphism of algebraic spaces over `S` induces a morphism of their extensions to `S'`. -/
def extendBaseMap {S S' : Scheme.{u}} (g : S ⟶ S') {F G : AlgebraicSpace S} (f : F ⟶ G) :
    extendBase g F ⟶ extendBase g G :=
  extendBasePresheafMap g f

/-- Extension of scalars `j_!` as a functor on algebraic spaces. -/
def extendBaseFunctor {S S' : Scheme.{u}} (g : S ⟶ S') :
    AlgebraicSpace S ⥤ AlgebraicSpace S' :=
  let laws : (∀ F : AlgebraicSpace S, extendBaseMap g (𝟙 F) = 𝟙 (extendBase g F)) ∧
      (∀ {F G H : AlgebraicSpace S} (f : F ⟶ G) (h : G ⟶ H),
        extendBaseMap g (f ≫ h) = extendBaseMap g f ≫ extendBaseMap g h) := by
    constructor
    · intro F
      rfl
    · intro F G H f h
      rfl
  { obj := fun F ↦ extendBase g F
    map := fun f ↦ extendBaseMap g f
    map_id := laws.1
    map_comp := laws.2 }

/-- The structure morphisms `extendBaseHom g F` are natural in `F`. -/
theorem extendBaseHom_naturality {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : AlgebraicSpace S} (f : F ⟶ G) :
    (extendBaseFunctor g).map f ≫ extendBaseHom g G = extendBaseHom g F := by
  rfl

/-- The comparison functor sending `F` to the object `(j_! F, j_! F ⟶ S)` of the slice. -/
def extendBaseOver {S S' : Scheme.{u}} (g : S ⟶ S') :
    AlgebraicSpace S ⥤ Over (ofOver (Over.mk g)) :=
  (extendBaseFunctor g).toOver (ofOver (Over.mk g)) (extendBaseHom g)
    (extendBaseHom_naturality g)

/-- On objects, `extendBaseOver g` is the slice object of `extendBaseHom g F`. -/
@[simp]
theorem extendBaseOver_obj {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    (extendBaseOver g).obj F = Over.mk (extendBaseHom g F) := by rfl

/-- The underlying algebraic space of `(extendBaseOver g).obj F` is `extendBase g F`. -/
@[simp]
theorem extendBaseOver_obj_left {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    ((extendBaseOver g).obj F).left = extendBase g F := by rfl

/-- The structure morphism of `(extendBaseOver g).obj F` is `extendBaseHom g F`. -/
@[simp]
theorem extendBaseOver_obj_hom {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    ((extendBaseOver g).obj F).hom = extendBaseHom g F := by rfl

/-- Sections of `X` over `j(T)` lying over the structure map of `T`. -/
def restrictOverSection {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) (T : Over S) : Type u :=
  { s : X.left.functorOfPoints.obj (op ((Over.map g).obj T)) //
    X.hom.app (op ((Over.map g).obj T)) s = structureIndex g T }

/-- Restriction of a fiber section along a morphism of schemes over `S`. -/
theorem restrictOverSection_map_mem {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T T' : Over S} (f : T' ⟶ T)
    (s : restrictOverSection X T) :
    X.hom.app (op ((Over.map g).obj T'))
        (X.left.functorOfPoints.map ((Over.map g).map f).op s.1) =
      structureIndex g T' := by
  have h := ConcreteCategory.congr_hom
    (X.hom.naturality ((Over.map g).map f).op) s.1
  change X.hom.app _ (X.left.functorOfPoints.map _ s.1) =
    (Over.map g).map f ≫ X.hom.app _ s.1 at h
  rw [h, s.2]
  apply Over.OverMorphism.ext
  exact Over.w f

/-- The inverse functor of points: the Type `u` fiber of `X.hom` over `structureIndex`. -/
def restrictOverPresheaf {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : (Over S)ᵒᵖ ⥤ Type u :=
  let obj := fun T : (Over S)ᵒᵖ ↦ restrictOverSection X T.unop
  let map : ∀ {T T' : (Over S)ᵒᵖ}, (T ⟶ T') → (obj T ⟶ obj T') :=
    fun f ↦ ofHom fun s ↦
      ⟨X.left.functorOfPoints.map ((Over.map g).map f.unop).op s.1,
        restrictOverSection_map_mem X f.unop s⟩
  let laws : (∀ T, map (𝟙 T) = 𝟙 (obj T)) ∧
      (∀ {T T' T'' : (Over S)ᵒᵖ} (f : T ⟶ T') (h : T' ⟶ T''),
        map (f ≫ h) = map f ≫ map h) := by
    constructor
    · intro T
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change X.left.functorOfPoints.map ((Over.map g).map (𝟙 T.unop)).op s.1 = s.1
      simp
    · intro T T' T'' f h
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change X.left.functorOfPoints.map ((Over.map g).map (f ≫ h).unop).op s.1 =
        X.left.functorOfPoints.map ((Over.map g).map h.unop).op
          (X.left.functorOfPoints.map ((Over.map g).map f.unop).op s.1)
      simp
  { obj := obj, map := map, map_id := laws.1, map_comp := laws.2 }

/-- The triangle identifying `j` of the index of `φ : T' ⟶ S` with `T'` itself. -/
theorem viewedIndexIso_w {S S' : Scheme.{u}} {g : S ⟶ S'} {T' : Over S'}
    (φ : T' ⟶ Over.mk g) :
    (Iso.refl ((Over.map g).obj (Over.mk φ.left)).left).hom ≫ T'.hom =
      ((Over.map g).obj (Over.mk φ.left)).hom := by
  change 𝟙 T'.left ≫ T'.hom = φ.left ≫ g
  rw [Category.id_comp]
  exact (Over.w φ).symm

/-- Viewing `T'` over `S` along `φ : T' ⟶ S` and then applying `j = Over.map g` recovers
`T'` up to the slice identification. -/
def viewedIndexIso {S S' : Scheme.{u}} {g : S ⟶ S'} {T' : Over S'}
    (φ : T' ⟶ Over.mk g) :
    (Over.map g).obj (Over.mk φ.left) ≅ T' :=
  let laws : (𝟙 T'.left ≫ ((Over.map g).obj (Over.mk φ.left)).hom = T'.hom) ∧
      (𝟙 T'.left ≫ 𝟙 T'.left = 𝟙 ((Over.map g).obj (Over.mk φ.left)).left) ∧
      (𝟙 T'.left ≫ 𝟙 T'.left = 𝟙 T'.left) := by
    refine ⟨?_, ?_, ?_⟩
    · change 𝟙 T'.left ≫ (φ.left ≫ g) = T'.hom
      rw [Category.id_comp]
      exact Over.w φ
    · change 𝟙 T'.left ≫ 𝟙 T'.left = 𝟙 T'.left
      exact Category.id_comp _
    · exact Category.id_comp _
  { hom := Over.homMk (𝟙 T'.left) (viewedIndexIso_w φ)
    inv := Over.homMk (𝟙 T'.left) laws.1
    hom_inv_id := by
      apply Over.OverMorphism.ext
      exact laws.2.1
    inv_hom_id := by
      apply Over.OverMorphism.ext
      exact laws.2.2 }

/-- The original atlas's structure map to `S`, recovered by native Yoneda fullness. -/
def restrictOverAtlasIndex {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : AtlasInput.scheme X.left ⟶ Over.mk g :=
  yoneda.preimage (AtlasInput.map X.left ≫ X.hom)

/-- The original atlas scheme, viewed over `S` through its actual structure map. -/
def restrictOverAtlas {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : Over S :=
  Over.mk (restrictOverAtlasIndex X).left

/-- Rebasement keeps exactly the original atlas's underlying scheme. -/
@[simp]
theorem restrictOverAtlas_left {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    (restrictOverAtlas X).left = (AtlasInput.scheme X.left).left := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transported original atlas section lies over the new structure map. -/
theorem restrictOverAtlasPoint_mem {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    X.hom.app (op ((Over.map g).obj (restrictOverAtlas X)))
        (X.left.functorOfPoints.map (viewedIndexIso (restrictOverAtlasIndex X)).hom.op
          ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _))) =
      structureIndex g (restrictOverAtlas X) := by
  have h := ConcreteCategory.congr_hom
    (X.hom.naturality (viewedIndexIso (restrictOverAtlasIndex X)).hom.op)
    ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _))
  change X.hom.app _ (X.left.functorOfPoints.map _
      ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _))) =
    (viewedIndexIso (restrictOverAtlasIndex X)).hom ≫
      X.hom.app _ ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _)) at h
  have hi := ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X)
    (NatTrans.congr_app (yoneda.map_preimage (AtlasInput.map X.left ≫ X.hom))
      (op (AtlasInput.scheme X.left))) (𝟙 _)
  change 𝟙 _ ≫ restrictOverAtlasIndex X = X.hom.app _
    ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _)) at hi
  refine h.trans ((congrArg (fun k ↦ (viewedIndexIso (restrictOverAtlasIndex X)).hom ≫ k)
    (hi.symm.trans (Category.id_comp _))).trans ?_)
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (restrictOverAtlasIndex X).left = (restrictOverAtlasIndex X).left
  exact Category.id_comp _

/-- The original atlas point, transported into the actual fibre presheaf. -/
def restrictOverAtlasPoint {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : restrictOverSection X (restrictOverAtlas X) :=
  ⟨X.left.functorOfPoints.map (viewedIndexIso (restrictOverAtlasIndex X)).hom.op
      ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _)),
    restrictOverAtlasPoint_mem X⟩

/-- The rebased atlas map is the Yoneda map of the transported original atlas point. -/
def restrictOverAtlasMap {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    yoneda.obj (restrictOverAtlas X) ⟶ restrictOverPresheaf X :=
  yonedaEquiv.symm (restrictOverAtlasPoint X)

set_option backward.isDefEq.respectTransparency false in
/-- On each test scheme, the new atlas map is the original atlas map on the same arrow. -/
theorem restrictOverAtlasMap_app_val {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T : Over S} (f : T ⟶ restrictOverAtlas X) :
    ((restrictOverAtlasMap X).app (op T) f).1 =
      (AtlasInput.map X.left).app (op ((Over.map g).obj T))
        ((Over.map g).map f ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom) := by
  change X.left.functorOfPoints.map ((Over.map g).map f).op
    (X.left.functorOfPoints.map (viewedIndexIso (restrictOverAtlasIndex X)).hom.op
      ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _))) = _
  calc
    _ = X.left.functorOfPoints.map
        ((viewedIndexIso (restrictOverAtlasIndex X)).hom.op ≫ ((Over.map g).map f).op)
        ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _)) :=
      (X.left.functorOfPoints.map_comp_apply _ _ _).symm
    _ = _ := by
      have h := (ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X)
        ((AtlasInput.map X.left).naturality
          (((Over.map g).map f ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom).op))
        (𝟙 _)).symm
      change X.left.functorOfPoints.map _
          ((AtlasInput.map X.left).app (op (AtlasInput.scheme X.left)) (𝟙 _)) =
        (AtlasInput.map X.left).app _
          (𝟙 _ ≫ ((Over.map g).map f ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom)) at h
      simpa only [Category.id_comp, op_comp] using h

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an algebraic space over the representable base preserves fppf descent. -/
theorem restrictOver_isSheaf {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (restrictOverPresheaf X) := by
  let G : Subfunctor (baseChangePresheaf g X.left.functorOfPoints) :=
    { obj := fun T ↦ {s | X.hom.app (op ((Over.map g).obj T.unop)) s = structureIndex g T.unop}
      map := fun f s hs ↦ restrictOverSection_map_mem X f.unop ⟨s, hs⟩ }
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf (Scheme.fppfTopology.over S) G.toFunctor
  apply (G.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).mp
    (isSheaf_baseChangePresheaf g _ X.left.isSheaf))).mpr
  intro U s hs
  change X.hom.app (op ((Over.map g).obj U.unop)) s = structureIndex g U.unop
  have hH := (isSheaf_iff_isSheaf_of_type _ _).mp
    (isSheaf_baseChangePresheaf g _ (ofOver_isSheaf (Over.mk g)))
  apply (hH _ hs).isSeparatedFor.ext
  intro V f hf
  change X.hom.app (op ((Over.map g).obj V))
    (X.left.functorOfPoints.map ((Over.map g).map f).op s) = structureIndex g V at hf
  have hn := ConcreteCategory.congr_hom (X.hom.naturality ((Over.map g).map f).op) s
  change X.hom.app (op ((Over.map g).obj V))
      (X.left.functorOfPoints.map ((Over.map g).map f).op s) =
    (Over.map g).map f ≫ X.hom.app (op ((Over.map g).obj U.unop)) s at hn
  change (Over.map g).map f ≫ X.hom.app (op ((Over.map g).obj U.unop)) s =
    (Over.map g).map f ≫ structureIndex g U.unop
  rw [← hn, hf]
  apply Over.OverMorphism.ext
  exact (Over.w f).symm

namespace RestrictOverDiagonal

variable {S S' : Scheme.{u}} {g : S ⟶ S'} (X : Over (ofOver (Over.mk g)))
variable {T : Over S}
variable (α : yoneda.obj T ⟶ restrictOverPresheaf X ⨯ restrictOverPresheaf X)

/-- The first given fibre section defining the diagonal test. -/
def first : restrictOverSection X T := yonedaEquiv (α ≫ prod.fst)

/-- The second given fibre section defining the diagonal test. -/
def second : restrictOverSection X T := yonedaEquiv (α ≫ prod.snd)

/-- The same pair of sections, considered on the original base. -/
def sourceMap : yoneda.obj ((Over.map g).obj T) ⟶
    X.left.functorOfPoints ⨯ X.left.functorOfPoints :=
  prod.lift (yonedaEquiv.symm (first X α).1) (yonedaEquiv.symm (second X α).1)

/-- The original supplied diagonal certificate supplies this representing scheme. -/
def sourceScheme : Over S' := X.left.representableDiagonal.pullback (sourceMap X α)

def sourceProjection : sourceScheme X α ⟶ (Over.map g).obj T :=
  X.left.representableDiagonal.snd (sourceMap X α)

def sourceIndex : sourceScheme X α ⟶ Over.mk g :=
  sourceProjection X α ≫ structureIndex g T

/-- The same original representing scheme, now over `S`. -/
def scheme : Over S := Over.mk (sourceIndex X α).left

def projection : scheme X α ⟶ T :=
  Over.homMk (sourceProjection X α).left (by rfl)

def sourcePoint : X.left.functorOfPoints.obj (op (sourceScheme X α)) :=
  yonedaEquiv (X.left.representableDiagonal.fst (sourceMap X α))

set_option backward.isDefEq.respectTransparency false in
/-- The original diagonal point restricts to the first given section. -/
theorem sourcePoint_first : sourcePoint X α =
    X.left.functorOfPoints.map (sourceProjection X α).op (first X α).1 := by
  have h := congrArg (fun β ↦ β ≫ prod.fst)
    (X.left.representableDiagonal.w (sourceMap X α))
  have h' : X.left.representableDiagonal.fst (sourceMap X α) =
      yoneda.map (sourceProjection X α) ≫ yonedaEquiv.symm (first X α).1 := by
    simpa [sourceMap, sourceProjection, Category.assoc] using h
  exact (congrArg yonedaEquiv h').trans
    ((yonedaEquiv_naturality _ _).symm.trans
      (congrArg (fun z ↦ X.left.functorOfPoints.map (sourceProjection X α).op z)
        (yonedaEquiv.apply_symm_apply _)))

set_option backward.isDefEq.respectTransparency false in
/-- The original diagonal point restricts to the second given section. -/
theorem sourcePoint_second : sourcePoint X α =
    X.left.functorOfPoints.map (sourceProjection X α).op (second X α).1 := by
  have h := congrArg (fun β ↦ β ≫ prod.snd)
    (X.left.representableDiagonal.w (sourceMap X α))
  have h' : X.left.representableDiagonal.fst (sourceMap X α) =
      yoneda.map (sourceProjection X α) ≫ yonedaEquiv.symm (second X α).1 := by
    simpa [sourceMap, sourceProjection, Category.assoc] using h
  exact (congrArg yonedaEquiv h').trans
    ((yonedaEquiv_naturality _ _).symm.trans
      (congrArg (fun z ↦ X.left.functorOfPoints.map (sourceProjection X α).op z)
        (yonedaEquiv.apply_symm_apply _)))

set_option backward.isDefEq.respectTransparency false in
/-- The original diagonal point has the base structure induced by its projection. -/
theorem point_mem :
    X.hom.app (op ((Over.map g).obj (scheme X α)))
        (X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op
          (sourcePoint X α)) = structureIndex g (scheme X α) := by
  have hp : X.hom.app (op (sourceScheme X α)) (sourcePoint X α) = sourceIndex X α := by
    rw [sourcePoint_first]
    have h := ConcreteCategory.congr_hom
      (X.hom.naturality (sourceProjection X α).op) (first X α).1
    change X.hom.app (op (sourceScheme X α))
        (X.left.functorOfPoints.map (sourceProjection X α).op (first X α).1) =
      sourceProjection X α ≫ X.hom.app (op ((Over.map g).obj T)) (first X α).1 at h
    exact h.trans (congrArg (fun k ↦ sourceProjection X α ≫ k) (first X α).2)
  have h := ConcreteCategory.congr_hom
    (X.hom.naturality (viewedIndexIso (sourceIndex X α)).hom.op) (sourcePoint X α)
  change X.hom.app _ (X.left.functorOfPoints.map _ (sourcePoint X α)) =
    (viewedIndexIso (sourceIndex X α)).hom ≫ X.hom.app _ (sourcePoint X α) at h
  refine h.trans ((congrArg (fun k ↦ (viewedIndexIso (sourceIndex X α)).hom ≫ k) hp).trans ?_)
  apply Over.OverMorphism.ext
  exact Category.id_comp _

def point : restrictOverSection X (scheme X α) :=
  ⟨X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op
      (sourcePoint X α), point_mem X α⟩

def map : yoneda.obj (scheme X α) ⟶ restrictOverPresheaf X :=
  yonedaEquiv.symm (point X α)

set_option backward.isDefEq.respectTransparency false in
/-- The rebased diagram retains the original two projections. -/
theorem w : map X α ≫ Limits.diag (restrictOverPresheaf X) =
    yoneda.map (projection X α) ≫ α := by
  have hi : (sourceProjection X α).op ≫
      (viewedIndexIso (sourceIndex X α)).hom.op = ((Over.map g).map (projection X α)).op := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  apply prod.hom_ext <;> apply yonedaEquiv.injective
  · simp only [Category.assoc, Limits.diag, prod.lift_fst, Category.comp_id,
      ← yonedaEquiv_naturality]
    rw [map, yonedaEquiv.apply_symm_apply]
    apply Subtype.ext
    change X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op
        (sourcePoint X α) =
      X.left.functorOfPoints.map ((Over.map g).map (projection X α)).op (first X α).1
    rw [sourcePoint_first, ← types_comp_apply, ← Functor.map_comp, hi]
    rfl
  · simp only [Category.assoc, Limits.diag, prod.lift_snd, Category.comp_id,
      ← yonedaEquiv_naturality]
    rw [map, yonedaEquiv.apply_symm_apply]
    apply Subtype.ext
    change X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op
        (sourcePoint X α) =
      X.left.functorOfPoints.map ((Over.map g).map (projection X α)).op (second X α).1
    rw [sourcePoint_second, ← types_comp_apply, ← Functor.map_comp, hi]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A fibre-compatible cone gives an actual cone for the original diagonal. -/
theorem sourceLift_condition {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    (Limits.diag X.left.functorOfPoints).app (op ((Over.map g).obj V)) x.1 =
      (sourceMap X α).app (op ((Over.map g).obj V)) ((Over.map g).map f) := by
  apply yonedaEquiv.symm.injective
  apply prod.hom_ext <;> apply yonedaEquiv.injective
  all_goals simp only [yonedaEquiv_comp, Equiv.apply_symm_apply,
    sourceMap, ← types_comp_apply, ← NatTrans.comp_app,
    prod.lift_fst, prod.lift_snd]
  · have hv := congrArg (fun z ↦ ((prod.fst :
        restrictOverPresheaf X ⨯ restrictOverPresheaf X ⟶ _).app (op V) z).1) h
    have ht := congrArg (fun β : yoneda.obj T ⟶ restrictOverPresheaf X ↦
      (β.app (op V) f).1) (yonedaEquiv.symm_apply_apply (α ≫ prod.fst))
    have hh := hv.trans ht.symm
    simp only [← types_comp_apply, ← NatTrans.comp_app, Limits.diag,
      prod.lift_fst, NatTrans.id_app, types_id_apply] at hh ⊢
    exact hh
  · have hv := congrArg (fun z ↦ ((prod.snd :
        restrictOverPresheaf X ⨯ restrictOverPresheaf X ⟶ _).app (op V) z).1) h
    have ht := congrArg (fun β : yoneda.obj T ⟶ restrictOverPresheaf X ↦
      (β.app (op V) f).1) (yonedaEquiv.symm_apply_apply (α ≫ prod.snd))
    have hh := hv.trans ht.symm
    simp only [← types_comp_apply, ← NatTrans.comp_app, Limits.diag,
      prod.lift_snd, NatTrans.id_app, types_id_apply] at hh ⊢
    exact hh

/-- The original supplied pullback inverse gives the actual lifted scheme arrow. -/
def sourceLift {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    (Over.map g).obj V ⟶ sourceScheme X α :=
  (PullbackCone.IsLimit.equivPullbackObj
    ((X.left.representableDiagonal.isPullback (sourceMap X α)).app
      (op ((Over.map g).obj V))).isLimit).symm
    ⟨⟨x.1, (Over.map g).map f⟩, sourceLift_condition X α x f h⟩

theorem liftPoint_mem {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    (sourceLift X α x f h).left ≫ (scheme X α).hom = V.hom := by
  have hp := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    ((X.left.representableDiagonal.isPullback (sourceMap X α)).app
        (op ((Over.map g).obj V))).isLimit
    ⟨⟨x.1, (Over.map g).map f⟩, sourceLift_condition X α x f h⟩
  change sourceLift X α x f h ≫ sourceProjection X α = (Over.map g).map f at hp
  have hp' := congrArg (fun k ↦ k.left) hp
  change (sourceLift X α x f h).left ≫ (sourceProjection X α).left = f.left at hp'
  change (sourceLift X α x f h).left ≫ ((sourceProjection X α).left ≫ T.hom) = V.hom
  rw [← Category.assoc, hp']
  exact Over.w f

/-- The pullback lift is the original lifted arrow, regarded over `S`. -/
def liftPoint {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    V ⟶ scheme X α :=
  Over.homMk (sourceLift X α x f h).left (liftPoint_mem X α x f h)

set_option backward.isDefEq.respectTransparency false in
/-- The original pullback lift recovers the given section. -/
theorem sourceLift_point {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    X.left.functorOfPoints.map (sourceLift X α x f h).op (sourcePoint X α) = x.1 := by
  have hp := PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
    ((X.left.representableDiagonal.isPullback (sourceMap X α)).app
      (op ((Over.map g).obj V))).isLimit
    ⟨⟨x.1, (Over.map g).map f⟩, sourceLift_condition X α x f h⟩
  change (X.left.representableDiagonal.fst (sourceMap X α)).app
    (op ((Over.map g).obj V)) (sourceLift X α x f h) = x.1 at hp
  exact (map_yonedaEquiv _ _).trans hp

set_option backward.isDefEq.respectTransparency false in
/-- The rebased lift recovers the given fibre section. -/
theorem liftPoint_map {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    (restrictOverPresheaf X).map (liftPoint X α x f h).op (point X α) = x := by
  apply Subtype.ext
  change X.left.functorOfPoints.map ((Over.map g).map (liftPoint X α x f h)).op
      (X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op (sourcePoint X α)) = x.1
  have hi : (viewedIndexIso (sourceIndex X α)).hom.op ≫
      ((Over.map g).map (liftPoint X α x f h)).op = (sourceLift X α x f h).op := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact Category.comp_id _
  exact (X.left.functorOfPoints.map_comp_apply _ _ _).symm.trans
    ((congrArg (fun k ↦ X.left.functorOfPoints.map k (sourcePoint X α)) hi).trans
      (sourceLift_point X α x f h))

set_option backward.isDefEq.respectTransparency false in
/-- The rebased lift recovers the test-scheme projection. -/
theorem liftPoint_projection {V : Over S} (x : restrictOverSection X V) (f : V ⟶ T)
    (h : (Limits.diag (restrictOverPresheaf X)).app (op V) x = α.app (op V) f) :
    liftPoint X α x f h ≫ projection X α = f := by
  have hp := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    ((X.left.representableDiagonal.isPullback (sourceMap X α)).app
      (op ((Over.map g).obj V))).isLimit
    ⟨⟨x.1, (Over.map g).map f⟩, sourceLift_condition X α x f h⟩
  change sourceLift X α x f h ≫ sourceProjection X α = (Over.map g).map f at hp
  apply Over.OverMorphism.ext
  exact congrArg (fun k ↦ k.left) hp

set_option backward.isDefEq.respectTransparency false in
/-- The section and the test-scheme projection jointly determine a rebased arrow. -/
theorem hom_ext {V : Over S} {a b : V ⟶ scheme X α}
    (h₁ : (restrictOverPresheaf X).map a.op (point X α) =
      (restrictOverPresheaf X).map b.op (point X α))
    (h₂ : a ≫ projection X α = b ≫ projection X α) : a = b := by
  have he : (Over.map g).map a ≫ (viewedIndexIso (sourceIndex X α)).hom =
      (Over.map g).map b ≫ (viewedIndexIso (sourceIndex X α)).hom := by
    apply X.left.representableDiagonal.hom_ext
    · apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
      have hh := congrArg Subtype.val h₁
      change X.left.functorOfPoints.map ((Over.map g).map a).op
          (X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op (sourcePoint X α)) =
        X.left.functorOfPoints.map ((Over.map g).map b).op
          (X.left.functorOfPoints.map (viewedIndexIso (sourceIndex X α)).hom.op (sourcePoint X α)) at hh
      change X.left.functorOfPoints.map
          ((Over.map g).map a ≫ (viewedIndexIso (sourceIndex X α)).hom).op (sourcePoint X α) =
        X.left.functorOfPoints.map
          ((Over.map g).map b ≫ (viewedIndexIso (sourceIndex X α)).hom).op (sourcePoint X α)
      exact (X.left.functorOfPoints.map_comp_apply _ _ _).trans
        (hh.trans (X.left.functorOfPoints.map_comp_apply _ _ _).symm)
    · apply Over.OverMorphism.ext
      have hh := congrArg (fun k ↦ k.left) h₂
      change a.left ≫ (sourceProjection X α).left = b.left ≫ (sourceProjection X α).left at hh
      change (a.left ≫ 𝟙 _) ≫ (sourceProjection X α).left =
        (b.left ≫ 𝟙 _) ≫ (sourceProjection X α).left
      simpa only [Category.comp_id] using hh
  apply Over.OverMorphism.ext
  have hh := congrArg (fun k ↦ k.left) he
  change a.left ≫ 𝟙 _ = b.left ≫ 𝟙 _ at hh
  simpa only [Category.comp_id] using hh

set_option backward.isDefEq.respectTransparency false in
/-- The universal lift is assembled pointwise from the supplied original pullback. -/
def lift (s : PullbackCone (Limits.diag (restrictOverPresheaf X)) α) :
    s.pt ⟶ yoneda.obj (scheme X α) where
  app V := ofHom fun x ↦ liftPoint X α (s.fst.app V x) (s.snd.app V x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V) x)
  naturality := by
    intro V W f
    apply ConcreteCategory.hom_ext
    intro x
    change liftPoint X α (s.fst.app W (s.pt.map f x)) (s.snd.app W (s.pt.map f x)) _ =
      f.unop ≫ liftPoint X α (s.fst.app V x) (s.snd.app V x) _
    apply hom_ext X α
    · rw [op_comp, Functor.map_comp, types_comp_apply, liftPoint_map, liftPoint_map]
      exact ConcreteCategory.congr_hom (s.fst.naturality f) x
    · rw [Category.assoc, liftPoint_projection, liftPoint_projection]
      exact ConcreteCategory.congr_hom (s.snd.naturality f) x

set_option backward.isDefEq.respectTransparency false in
/-- The explicit rebased cone is a pullback. -/
theorem isPullback :
    IsPullback (map X α) (yoneda.map (projection X α))
      (Limits.diag (restrictOverPresheaf X)) α :=
  IsPullback.of_isLimit
    (PullbackCone.isLimitAux
      (PullbackCone.mk (map X α) (yoneda.map (projection X α)) (w X α))
      (lift X α) (by
        intro s
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        exact liftPoint_map X α _ _ _) (by
        intro s
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        exact liftPoint_projection X α _ _ _) (by
        intro s m hm
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        change m.app V x = liftPoint X α (s.fst.app V x) (s.snd.app V x) _
        apply hom_ext X α
        · rw [liftPoint_map]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm WalkingCospan.left) V) x
        · rw [liftPoint_projection]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm WalkingCospan.right) V) x))

end RestrictOverDiagonal

/-- The relative diagonal of the fibre presheaf is representable. -/
theorem restrictOver_representableDiagonal {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    yoneda.relativelyRepresentable (Limits.diag (restrictOverPresheaf X)) := by
  intro T α
  exact ⟨RestrictOverDiagonal.scheme X α, RestrictOverDiagonal.projection X α,
    RestrictOverDiagonal.map X α, RestrictOverDiagonal.isPullback X α⟩

namespace RestrictOverAtlasPullback

variable {S S' : Scheme.{u}} {g : S ⟶ S'} (X : Over (ofOver (Over.mk g)))
variable {T : Over S} (α : yoneda.obj T ⟶ restrictOverPresheaf X)

/-- The given fibre section considered as an original section over `S'`. -/
def sourceMap : yoneda.obj ((Over.map g).obj T) ⟶ X.left.functorOfPoints :=
  yonedaEquiv.symm (yonedaEquiv α).1

/-- The original atlas certificate supplies this actual pullback scheme. -/
def sourceScheme : Over S' :=
  (AtlasInput.representableEtale X.left).1.pullback (sourceMap X α)

def sourceProjection : sourceScheme X α ⟶ (Over.map g).obj T :=
  (AtlasInput.representableEtale X.left).1.snd (sourceMap X α)

def sourceAtlasProjection : sourceScheme X α ⟶ AtlasInput.scheme X.left :=
  (AtlasInput.representableEtale X.left).1.fst' (sourceMap X α)

def sourceIndex : sourceScheme X α ⟶ Over.mk g :=
  sourceProjection X α ≫ structureIndex g T

/-- The original pullback scheme with its induced map to `S`. -/
def scheme : Over S := Over.mk (sourceIndex X α).left

def projection : scheme X α ⟶ T :=
  Over.homMk (sourceProjection X α).left (by rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The original atlas projection commutes with the structure maps to `S`. -/
theorem atlasProjection_w :
    (sourceAtlasProjection X α).left ≫ (restrictOverAtlas X).hom =
      (scheme X α).hom := by
  have hs : sourceMap X α ≫ X.hom = yoneda.map (structureIndex g T) := by
    apply yonedaEquiv.injective
    change X.hom.app _ (yonedaEquiv (sourceMap X α)) = structureIndex g T
    rw [sourceMap, yonedaEquiv.apply_symm_apply]
    exact (yonedaEquiv α).2
  have he : yoneda.map (sourceAtlasProjection X α ≫ restrictOverAtlasIndex X) =
      yoneda.map (sourceProjection X α ≫ structureIndex g T) := by
    simp only [Functor.map_comp, restrictOverAtlasIndex, Functor.map_preimage]
    have hw := ((AtlasInput.representableEtale X.left).1.isPullback' (sourceMap X α)).w
    change yoneda.map (sourceAtlasProjection X α) ≫ AtlasInput.map X.left =
      yoneda.map (sourceProjection X α) ≫ sourceMap X α at hw
    rw [← Category.assoc, hw, Category.assoc, hs]
  exact congrArg (fun k ↦ k.left) (yoneda.map_injective he)

def atlasProjection : scheme X α ⟶ restrictOverAtlas X :=
  Over.homMk (sourceAtlasProjection X α).left (atlasProjection_w X α)

set_option backward.isDefEq.respectTransparency false in
/-- The rebased atlas pullback has the original two scheme projections. -/
theorem w : yoneda.map (atlasProjection X α) ≫ restrictOverAtlasMap X =
    yoneda.map (projection X α) ≫ α := by
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
  rw [yonedaEquiv_naturality]
  apply Subtype.ext
  change ((restrictOverAtlasMap X).app (op (scheme X α)) (atlasProjection X α)).1 =
    X.left.functorOfPoints.map ((Over.map g).map (projection X α)).op (yonedaEquiv α).1
  rw [restrictOverAtlasMap_app_val]
  have hw := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      ((AtlasInput.representableEtale X.left).1.isPullback' (sourceMap X α)).w
      (op ((Over.map g).obj (scheme X α))))
    (viewedIndexIso (sourceIndex X α)).hom
  change (AtlasInput.map X.left).app _
      ((viewedIndexIso (sourceIndex X α)).hom ≫ sourceAtlasProjection X α) =
    (sourceMap X α).app _
      ((viewedIndexIso (sourceIndex X α)).hom ≫ sourceProjection X α) at hw
  have h₁ : (Over.map g).map (atlasProjection X α) ≫
      (viewedIndexIso (restrictOverAtlasIndex X)).hom =
    (viewedIndexIso (sourceIndex X α)).hom ≫ sourceAtlasProjection X α := by
    apply Over.OverMorphism.ext
    change (sourceAtlasProjection X α).left ≫ 𝟙 _ = 𝟙 _ ≫ (sourceAtlasProjection X α).left
    rw [Category.comp_id, Category.id_comp]
  have h₂ : (viewedIndexIso (sourceIndex X α)).hom ≫ sourceProjection X α =
      (Over.map g).map (projection X α) := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  rw [h₁]
  refine hw.trans ?_
  rw [h₂]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A cone in the new base is a cone for the given original atlas pullback. -/
theorem sourceLift_condition {V : Over S} (a : V ⟶ restrictOverAtlas X) (f : V ⟶ T)
    (h : (restrictOverAtlasMap X).app (op V) a = α.app (op V) f) :
    (AtlasInput.map X.left).app (op ((Over.map g).obj V))
        ((Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom) =
      (sourceMap X α).app (op ((Over.map g).obj V)) ((Over.map g).map f) := by
  have hv := congrArg Subtype.val h
  rw [restrictOverAtlasMap_app_val] at hv
  have ht := congrArg (fun β : yoneda.obj T ⟶ restrictOverPresheaf X ↦
    (β.app (op V) f).1) (yonedaEquiv.symm_apply_apply α)
  change X.left.functorOfPoints.map ((Over.map g).map f).op (yonedaEquiv α).1 =
    (α.app (op V) f).1 at ht
  exact hv.trans ht.symm

/-- The lifted original arrow comes from the input atlas's actual pullback limit. -/
def sourceLift {V : Over S} (a : V ⟶ restrictOverAtlas X) (f : V ⟶ T)
    (h : (restrictOverAtlasMap X).app (op V) a = α.app (op V) f) :
    (Over.map g).obj V ⟶ sourceScheme X α :=
  (PullbackCone.IsLimit.equivPullbackObj
    (((AtlasInput.representableEtale X.left).1.isPullback (sourceMap X α)).app
      (op ((Over.map g).obj V))).isLimit).symm
    ⟨⟨(Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom,
      (Over.map g).map f⟩, sourceLift_condition X α a f h⟩

theorem liftPoint_mem {V : Over S} (a : V ⟶ restrictOverAtlas X) (f : V ⟶ T)
    (h : (restrictOverAtlasMap X).app (op V) a = α.app (op V) f) :
    (sourceLift X α a f h).left ≫ (scheme X α).hom = V.hom := by
  have hp := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    (((AtlasInput.representableEtale X.left).1.isPullback (sourceMap X α)).app
        (op ((Over.map g).obj V))).isLimit
    ⟨⟨(Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom,
          (Over.map g).map f⟩, sourceLift_condition X α a f h⟩
  change sourceLift X α a f h ≫ sourceProjection X α = (Over.map g).map f at hp
  have hp' := congrArg (fun k ↦ k.left) hp
  change (sourceLift X α a f h).left ≫ (sourceProjection X α).left = f.left at hp'
  change (sourceLift X α a f h).left ≫ ((sourceProjection X α).left ≫ T.hom) = V.hom
  rw [← Category.assoc, hp']
  exact Over.w f

/-- Its underlying scheme arrow is unchanged when regarded over `S`. -/
def liftPoint {V : Over S} (a : V ⟶ restrictOverAtlas X) (f : V ⟶ T)
    (h : (restrictOverAtlasMap X).app (op V) a = α.app (op V) f) :
    V ⟶ scheme X α :=
  Over.homMk (sourceLift X α a f h).left (liftPoint_mem X α a f h)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted arrow has the prescribed atlas projection. -/
theorem liftPoint_atlasProjection {V : Over S} (a : V ⟶ restrictOverAtlas X) (f : V ⟶ T)
    (h : (restrictOverAtlasMap X).app (op V) a = α.app (op V) f) :
    liftPoint X α a f h ≫ atlasProjection X α = a := by
  have hp := PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
    (((AtlasInput.representableEtale X.left).1.isPullback (sourceMap X α)).app
      (op ((Over.map g).obj V))).isLimit
    ⟨⟨(Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom,
      (Over.map g).map f⟩, sourceLift_condition X α a f h⟩
  change ((AtlasInput.representableEtale X.left).1.fst (sourceMap X α)).app
    (op ((Over.map g).obj V)) (sourceLift X α a f h) =
      (Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom at hp
  rw [← (AtlasInput.representableEtale X.left).1.map_fst' (sourceMap X α)] at hp
  change sourceLift X α a f h ≫ sourceAtlasProjection X α =
    (Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom at hp
  apply Over.OverMorphism.ext
  have hp' := congrArg (fun k ↦ k.left) hp
  change (sourceLift X α a f h).left ≫ (sourceAtlasProjection X α).left = a.left ≫ 𝟙 _ at hp'
  exact hp'.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted arrow has the prescribed test-scheme projection. -/
theorem liftPoint_projection {V : Over S} (a : V ⟶ restrictOverAtlas X) (f : V ⟶ T)
    (h : (restrictOverAtlasMap X).app (op V) a = α.app (op V) f) :
    liftPoint X α a f h ≫ projection X α = f := by
  have hp := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    (((AtlasInput.representableEtale X.left).1.isPullback (sourceMap X α)).app
      (op ((Over.map g).obj V))).isLimit
    ⟨⟨(Over.map g).map a ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom,
      (Over.map g).map f⟩, sourceLift_condition X α a f h⟩
  change sourceLift X α a f h ≫ sourceProjection X α = (Over.map g).map f at hp
  apply Over.OverMorphism.ext
  exact congrArg (fun k ↦ k.left) hp

set_option backward.isDefEq.respectTransparency false in
/-- The two rebased scheme projections jointly determine an arrow. -/
theorem hom_ext {V : Over S} {a b : V ⟶ scheme X α}
    (h₁ : a ≫ atlasProjection X α = b ≫ atlasProjection X α)
    (h₂ : a ≫ projection X α = b ≫ projection X α) : a = b := by
  have he : (Over.map g).map a ≫ (viewedIndexIso (sourceIndex X α)).hom =
      (Over.map g).map b ≫ (viewedIndexIso (sourceIndex X α)).hom := by
    apply (AtlasInput.representableEtale X.left).1.hom_ext'
    · apply Over.OverMorphism.ext
      have hh := congrArg (fun k ↦ k.left) h₁
      change a.left ≫ (sourceAtlasProjection X α).left =
        b.left ≫ (sourceAtlasProjection X α).left at hh
      change (a.left ≫ 𝟙 _) ≫ (sourceAtlasProjection X α).left =
        (b.left ≫ 𝟙 _) ≫ (sourceAtlasProjection X α).left
      simpa only [Category.comp_id] using hh
    · apply Over.OverMorphism.ext
      have hh := congrArg (fun k ↦ k.left) h₂
      change a.left ≫ (sourceProjection X α).left = b.left ≫ (sourceProjection X α).left at hh
      change (a.left ≫ 𝟙 _) ≫ (sourceProjection X α).left =
        (b.left ≫ 𝟙 _) ≫ (sourceProjection X α).left
      simpa only [Category.comp_id] using hh
  apply Over.OverMorphism.ext
  have hh := congrArg (fun k ↦ k.left) he
  change a.left ≫ 𝟙 _ = b.left ≫ 𝟙 _ at hh
  simpa only [Category.comp_id] using hh

set_option backward.isDefEq.respectTransparency false in
/-- Universal maps are the actual pointwise lifts of the given original pullback. -/
def lift (s : PullbackCone (restrictOverAtlasMap X) α) :
    s.pt ⟶ yoneda.obj (scheme X α) where
  app V := ofHom fun x ↦ liftPoint X α (s.fst.app V x) (s.snd.app V x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V) x)
  naturality := by
    intro V W f
    apply ConcreteCategory.hom_ext
    intro x
    change liftPoint X α (s.fst.app W (s.pt.map f x)) (s.snd.app W (s.pt.map f x)) _ =
      f.unop ≫ liftPoint X α (s.fst.app V x) (s.snd.app V x) _
    apply hom_ext X α
    · rw [Category.assoc, liftPoint_atlasProjection, liftPoint_atlasProjection]
      exact ConcreteCategory.congr_hom (s.fst.naturality f) x
    · rw [Category.assoc, liftPoint_projection, liftPoint_projection]
      exact ConcreteCategory.congr_hom (s.snd.naturality f) x

set_option backward.isDefEq.respectTransparency false in
/-- The representability certificate stores this explicit universal map. -/
theorem isPullback :
    IsPullback (yoneda.map (atlasProjection X α)) (yoneda.map (projection X α))
      (restrictOverAtlasMap X) α :=
  IsPullback.of_isLimit
    (PullbackCone.isLimitAux
      (PullbackCone.mk (yoneda.map (atlasProjection X α))
        (yoneda.map (projection X α)) (w X α))
      (lift X α) (by
        intro s
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        exact liftPoint_atlasProjection X α _ _ _) (by
        intro s
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        exact liftPoint_projection X α _ _ _) (by
        intro s m hm
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        change m.app V x = liftPoint X α (s.fst.app V x) (s.snd.app V x) _
        apply hom_ext X α
        · rw [liftPoint_atlasProjection]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm WalkingCospan.left) V) x
        · rw [liftPoint_projection]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm WalkingCospan.right) V) x))

/-- Étaleness is exactly the original supplied atlas's property on the same scheme arrow. -/
theorem projection_etale : (MorphismProperty.over (@Etale)) (projection X α) := by
  change Etale (sourceProjection X α).left
  exact (AtlasInput.representableEtale X.left).property_snd (sourceMap X α)

end RestrictOverAtlasPullback

/-- The original atlas map, viewed over `S`, is representable and étale. -/
theorem restrictOverAtlas_presheafEtale {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    (MorphismProperty.over (@Etale)).presheaf (restrictOverAtlasMap X) := by
  letI : (MorphismProperty.over (@Etale) (X := S)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage (@Etale) (Over.forget S)
  apply MorphismProperty.relative.of_exists
  intro T α
  exact ⟨RestrictOverAtlasPullback.scheme X α,
    yoneda.map (RestrictOverAtlasPullback.atlasProjection X α),
    RestrictOverAtlasPullback.projection X α, RestrictOverAtlasPullback.isPullback X α,
    RestrictOverAtlasPullback.projection_etale X α⟩

set_option backward.isDefEq.respectTransparency false in
/-- The explicit atlas image sieve is covering on every fibre section. -/
theorem restrictOverAtlas_imageSieve_mem {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T : Over S} (s : restrictOverSection X T) :
    Presheaf.imageSieve (restrictOverAtlasMap X) s ∈ (Scheme.etaleTopology.over S) T := by
  let R := Presheaf.imageSieve (AtlasInput.map X.left) s.1
  have hR := (AtlasInput.locallySurjective X.left).imageSieve_mem s.1
  change R ∈ (Scheme.etaleTopology.over S') ((Over.map g).obj T) at hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  apply Scheme.etaleTopology.superset_covering _ hR
  intro V k hk
  have ho := (Sieve.overEquiv_iff R k).mp hk
  let f : Over.mk (k ≫ T.hom) ⟶ T := Over.homMk k
  let f' : Over.mk (k ≫ ((Over.map g).obj T).hom) ⟶ (Over.map g).obj T := Over.homMk k
  have hr : R ((Over.map g).map f) := by
    let c : (Over.map g).obj (Over.mk (k ≫ T.hom)) ⟶
        Over.mk (k ≫ ((Over.map g).obj T).hom) :=
      Over.homMk (𝟙 V) (by simp [Category.assoc])
    have he : (Over.map g).map f = c ≫ f' := by
      apply Over.OverMorphism.ext
      exact (Category.id_comp k).symm
    rw [he]
    exact R.downward_closed ho c
  obtain ⟨a, ha⟩ := hr
  have hi := ConcreteCategory.congr_hom (CC := fun X : Type u ↦ X)
    (NatTrans.congr_app (yoneda.map_preimage (AtlasInput.map X.left ≫ X.hom))
      (op ((Over.map g).obj (Over.mk (k ≫ T.hom))))) a
  change a ≫ restrictOverAtlasIndex X =
    X.hom.app _ ((AtlasInput.map X.left).app _ a) at hi
  have hn := ConcreteCategory.congr_hom (X.hom.naturality ((Over.map g).map f).op) s.1
  change X.hom.app (op ((Over.map g).obj (Over.mk (k ≫ T.hom))))
      (X.left.functorOfPoints.map ((Over.map g).map f).op s.1) =
    (Over.map g).map f ≫ X.hom.app (op ((Over.map g).obj T)) s.1 at hn
  have hindex : a ≫ restrictOverAtlasIndex X = (Over.map g).map f ≫ structureIndex g T :=
    hi.trans ((congrArg (fun z ↦ X.hom.app _ z) ha).trans
      (hn.trans (congrArg (fun z ↦ (Over.map g).map f ≫ z) s.2)))
  have hb : a.left ≫ (restrictOverAtlas X).hom = k ≫ T.hom :=
    congrArg (fun z ↦ z.left) hindex
  let b : Over.mk (k ≫ T.hom) ⟶ restrictOverAtlas X := Over.homMk a.left hb
  apply (Sieve.overEquiv_iff (Presheaf.imageSieve (restrictOverAtlasMap X) s) k).mpr
  change ∃ b : Over.mk (k ≫ T.hom) ⟶ restrictOverAtlas X,
    (restrictOverAtlasMap X).app (op (Over.mk (k ≫ T.hom))) b =
      (restrictOverPresheaf X).map f.op s
  refine ⟨b, ?_⟩
  apply Subtype.ext
  rw [restrictOverAtlasMap_app_val]
  have harrow : (Over.map g).map b ≫ (viewedIndexIso (restrictOverAtlasIndex X)).hom = a := by
    apply Over.OverMorphism.ext
    exact Category.comp_id _
  rw [harrow]
  exact ha

/-- The original covering atlas remains locally surjective after viewing it over `S`. -/
theorem restrictOverAtlas_locallySurjective {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (restrictOverAtlasMap X) where
  imageSieve_mem s := restrictOverAtlas_imageSieve_mem X s

/-- The fiber presheaf of an algebraic space over the representable base is an fppf sheaf
with representable diagonal and a representable étale locally-surjective atlas. -/
theorem restrictOver_spec {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (restrictOverPresheaf X) ∧
      yoneda.relativelyRepresentable (Limits.diag (restrictOverPresheaf X)) ∧
        ∃ (U : Over S) (p : yoneda.obj U ⟶ restrictOverPresheaf X),
          (MorphismProperty.over (@Etale)).presheaf p ∧
            Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p :=
  ⟨restrictOver_isSheaf X, restrictOver_representableDiagonal X,
    restrictOverAtlas X, restrictOverAtlasMap X,
    restrictOverAtlas_presheafEtale X, restrictOverAtlas_locallySurjective X⟩

/-- The algebraic space over `S` associated to a pair `(F', F' ⟶ S)` over `S'`. -/
def restrictOver {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : AlgebraicSpace S :=
  ofFunctor (restrictOverPresheaf X) (restrictOver_spec X).1
    (restrictOver_spec X).2.1 (restrictOver_spec X).2.2

/-- The functor of points of `restrictOver X` is the fiber presheaf of `X.hom`. -/
@[simp]
theorem restrictOver_functorOfPoints {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    (restrictOver X).functorOfPoints = restrictOverPresheaf X := by rfl

/-- A morphism of pairs over `S` induces a map of fiber sections. -/
theorem restrictOverMap_mem {S S' : Scheme.{u}} {g : S ⟶ S'}
    {X Y : Over (ofOver (Over.mk g))} (f : X ⟶ Y) {T : Over S}
    (s : restrictOverSection X T) :
    Y.hom.app (op ((Over.map g).obj T))
        (f.left.app (op ((Over.map g).obj T)) s.1) =
      structureIndex g T := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Over.w f) (op ((Over.map g).obj T))) s.1
  exact h.trans s.2

/-- A morphism of pairs over `S'` induces a morphism of the associated spaces over `S`. -/
def restrictOverMap {S S' : Scheme.{u}} {g : S ⟶ S'}
    {X Y : Over (ofOver (Over.mk g))} (f : X ⟶ Y) :
    restrictOver X ⟶ restrictOver Y where
  app T := ofHom fun s ↦
    ⟨f.left.app (op ((Over.map g).obj T.unop)) s.1, restrictOverMap_mem f s⟩
  naturality := by
    intro T U k
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (f.left.naturality ((Over.map g).map k.unop).op) s.1

/-- The inverse comparison functor, sending a pair `(F', F' ⟶ S)` to its fiber over `S`. -/
def restrictOverFunctor {S S' : Scheme.{u}} (g : S ⟶ S') :
    Over (ofOver (Over.mk g)) ⥤ AlgebraicSpace S :=
  let laws : (∀ X : Over (ofOver (Over.mk g)),
      restrictOverMap (𝟙 X) = 𝟙 (restrictOver X)) ∧
      (∀ {X Y Z : Over (ofOver (Over.mk g))} (f : X ⟶ Y) (h : Y ⟶ Z),
        restrictOverMap (f ≫ h) = restrictOverMap f ≫ restrictOverMap h) := by
    constructor
    · intro X
      rfl
    · intro X Y Z f h
      rfl
  { obj := fun X ↦ restrictOver X
    map := fun f ↦ restrictOverMap f
    map_id := laws.1
    map_comp := laws.2 }

/-- A section of `F` lies in the fiber of `extendBaseHom g F` over `structureIndex`. -/
theorem extendBaseUnitHom_app_mem {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S) {T : Over S} (s : F.functorOfPoints.obj (op T)) :
    (extendBaseHom g F).app (op ((Over.map g).obj T))
        ⟨structureIndex g T,
          F.functorOfPoints.map (eqToHom (structureIndex_mk g T).symm).op s⟩ =
      structureIndex g T := by rfl

/-- The component of the unit at an object of `Over S`. -/
def extendBaseUnitHom_app {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S) {T : Over S} (s : F.functorOfPoints.obj (op T)) :
    restrictOverSection (Over.mk (extendBaseHom g F)) T :=
  ⟨⟨structureIndex g T,
      F.functorOfPoints.map (eqToHom (structureIndex_mk g T).symm).op s⟩,
    extendBaseUnitHom_app_mem g F s⟩

set_option backward.isDefEq.respectTransparency false in
/-- The unit morphism `F ⟶ restrictOver (j_! F ⟶ S)`. -/
def extendBaseUnitHom {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    F ⟶ restrictOver (Over.mk (extendBaseHom g F)) where
  app T := ofHom fun s ↦ extendBaseUnitHom_app g F s
  naturality := by
    intro T U f
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change (⟨structureIndex g U.unop, F.functorOfPoints.map (𝟙 U)
        (F.functorOfPoints.map f s)⟩ :
      Σ φ : (Over.map g).obj U.unop ⟶ Over.mk g,
        F.functorOfPoints.obj (op (Over.mk φ.left))) =
      ⟨(Over.map g).map f.unop ≫ structureIndex g T.unop,
        F.functorOfPoints.map
          (restrictIndex ((Over.map g).map f.unop) (structureIndex g T.unop)).op
          (F.functorOfPoints.map (𝟙 T) s)⟩
    have hn := ConcreteCategory.congr_hom
      ((extendBasePresheafUnit g F.functorOfPoints).naturality f) s
    change (⟨structureIndex g U.unop, F.functorOfPoints.map f s⟩ :
      Σ φ : (Over.map g).obj U.unop ⟶ Over.mk g,
        F.functorOfPoints.obj (op (Over.mk φ.left))) =
      ⟨(Over.map g).map f.unop ≫ structureIndex g T.unop,
        F.functorOfPoints.map
          (restrictIndex ((Over.map g).map f.unop) (structureIndex g T.unop)).op s⟩ at hn
    simp only [Functor.map_id_apply]
    exact hn

/-- The index of a fiber of `extendBaseHom g F` over `structureIndex` recovers `T`. -/
theorem restrictOverSection_extendBase_mk {S S' : Scheme.{u}} (g : S ⟶ S')
    {F : AlgebraicSpace S} {T : Over S}
    (σ : restrictOverSection (Over.mk (extendBaseHom g F)) T) :
    Over.mk σ.1.1.left = T := by
  have h := σ.property
  change σ.1.1 = structureIndex g T at h
  exact (congrArg (fun φ ↦ Over.mk φ.left) h).trans (structureIndex_mk g T)

/-- The inverse unit extracts the `F`-component of a fiber of `extendBaseHom`. -/
def extendBaseUnitInv_app {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S) {T : Over S}
    (σ : restrictOverSection (Over.mk (extendBaseHom g F)) T) :
    F.functorOfPoints.obj (op T) :=
  F.functorOfPoints.map (eqToHom (restrictOverSection_extendBase_mk g σ).symm).op σ.1.2

set_option backward.isDefEq.respectTransparency false in
/-- The inverse unit morphism `restrictOver (j_! F ⟶ S) ⟶ F`. -/
def extendBaseUnitInv {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    restrictOver (Over.mk (extendBaseHom g F)) ⟶ F where
  app T := ofHom fun σ ↦ extendBaseUnitInv_app g F σ
  naturality := by
    intro T U f
    apply ConcreteCategory.hom_ext
    intro σ
    have aux : ∀ (A B : Over S) (k : B ⟶ A)
        (σ : restrictOverSection (Over.mk (extendBaseHom g F)) A),
        extendBaseUnitInv_app g F
            ((restrictOverPresheaf (Over.mk (extendBaseHom g F))).map k.op σ) =
          F.functorOfPoints.map k.op (extendBaseUnitInv_app g F σ) := by
      intro A B k σ
      obtain ⟨⟨φ, s⟩, h⟩ := σ
      change φ = structureIndex g A at h
      subst φ
      obtain ⟨A, a, rfl⟩ := A.mk_surjective
      obtain ⟨B, b, rfl⟩ := B.mk_surjective
      obtain ⟨k, hk, rfl⟩ := Over.homMk_surjective k
      change B ⟶ A at k
      change k ≫ a = b at hk
      subst b
      change F.functorOfPoints.map (𝟙 _) (F.functorOfPoints.map _ s) =
        F.functorOfPoints.map _ (F.functorOfPoints.map (𝟙 _) s)
      simp only [Functor.map_id_apply]
      rfl
    exact aux T.unop U.unop f.unop σ

set_option backward.isDefEq.respectTransparency false in
/-- The unit isomorphism of the change-of-base equivalence, at an algebraic space over `S`. -/
def extendBaseUnitAppIso {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    F ≅ restrictOver ((extendBaseOver g).obj F) :=
  let laws : (extendBaseUnitHom g F ≫ extendBaseUnitInv g F = 𝟙 F) ∧
      (extendBaseUnitInv g F ≫ extendBaseUnitHom g F =
        𝟙 (restrictOver ((extendBaseOver g).obj F))) := by
    constructor
    · apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro s
      change F.functorOfPoints.map (𝟙 T) (F.functorOfPoints.map (𝟙 T) s) = s
      simp
    · apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro σ
      obtain ⟨⟨φ, s⟩, h⟩ := σ
      change φ = structureIndex g T.unop at h
      subst φ
      apply Subtype.ext
      change (⟨structureIndex g T.unop,
        F.functorOfPoints.map (𝟙 T) (F.functorOfPoints.map (𝟙 T) s)⟩ :
        Σ φ : ((Over.map g).obj T.unop) ⟶ Over.mk g,
          F.functorOfPoints.obj (op (Over.mk φ.left))) = ⟨structureIndex g T.unop, s⟩
      simp
  { hom := extendBaseUnitHom g F
    inv := extendBaseUnitInv g F
    hom_inv_id := laws.1
    inv_hom_id := laws.2 }

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the unit components. -/
theorem extendBaseUnitIso_naturality {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : AlgebraicSpace S} (f : F ⟶ G) :
    f ≫ (extendBaseUnitAppIso g G).hom =
      (extendBaseUnitAppIso g F).hom ≫
        (extendBaseOver g ⋙ restrictOverFunctor g).map f := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  change (⟨structureIndex g T.unop, G.functorOfPoints.map (𝟙 T) (f.app T s)⟩ :
    Σ φ : ((Over.map g).obj T.unop) ⟶ Over.mk g,
      G.functorOfPoints.obj (op (Over.mk φ.left))) =
    ⟨structureIndex g T.unop, f.app T (F.functorOfPoints.map (𝟙 T) s)⟩
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The unit isomorphism `𝟭 ≅ extendBaseOver g ⋙ restrictOverFunctor g`. -/
def extendBaseUnitIso {S S' : Scheme.{u}} (g : S ⟶ S') :
    𝟭 (AlgebraicSpace S) ≅ extendBaseOver g ⋙ restrictOverFunctor g :=
  let laws : (∀ {F G : AlgebraicSpace S} (f : F ⟶ G),
      (extendBaseOver g ⋙ restrictOverFunctor g).map f ≫ extendBaseUnitInv g G =
        extendBaseUnitInv g F ≫ f) ∧
      (∀ F : AlgebraicSpace S,
        extendBaseUnitHom g F ≫ extendBaseUnitInv g F = 𝟙 F) ∧
      (∀ F : AlgebraicSpace S,
        extendBaseUnitInv g F ≫ extendBaseUnitHom g F =
          𝟙 ((extendBaseOver g ⋙ restrictOverFunctor g).obj F)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro F G f
      apply (cancel_epi (extendBaseUnitAppIso g F).hom).1
      change (extendBaseUnitAppIso g F).hom ≫
          ((extendBaseOver g ⋙ restrictOverFunctor g).map f ≫ (extendBaseUnitAppIso g G).inv) =
        (extendBaseUnitAppIso g F).hom ≫ ((extendBaseUnitAppIso g F).inv ≫ f)
      rw [← Category.assoc, ← extendBaseUnitIso_naturality g f]
      simp [Category.assoc]
    · intro F
      exact (extendBaseUnitAppIso g F).hom_inv_id
    · intro F
      exact (extendBaseUnitAppIso g F).inv_hom_id
  { hom :=
      { app := fun F ↦ extendBaseUnitHom g F
        naturality := fun _ _ f ↦ extendBaseUnitIso_naturality g f }
    inv :=
      { app := fun F ↦ extendBaseUnitInv g F
        naturality := fun _ _ f ↦ laws.1 f }
    hom_inv_id := by
      apply NatTrans.ext
      funext F
      exact laws.2.1 F
    inv_hom_id := by
      apply NatTrans.ext
      funext F
      exact laws.2.2 F }

/-- Transporting a fiber section along `viewedIndexIso` yields a section of `X.left`. -/
def extendBaseCounitHom_app {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T' : Over S'}
    (σ : (extendBasePresheaf g (restrictOverPresheaf X)).obj (op T')) :
    X.left.functorOfPoints.obj (op T') :=
  X.left.functorOfPoints.map (viewedIndexIso σ.1).inv.op σ.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The forward counit map `j_! (restrictOver X) ⟶ X.left`. -/
def extendBaseCounitHom {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    extendBase g (restrictOver X) ⟶ X.left where
  app T' := ofHom fun σ ↦ extendBaseCounitHom_app X σ
  naturality := by
    intro T U f
    apply ConcreteCategory.hom_ext
    intro σ
    change X.left.functorOfPoints.map (viewedIndexIso (f.unop ≫ σ.1)).inv.op
        (X.left.functorOfPoints.map ((Over.map g).map (restrictIndex f.unop σ.1)).op σ.2.1) =
      X.left.functorOfPoints.map f
        (X.left.functorOfPoints.map (viewedIndexIso σ.1).inv.op σ.2.1)
    have hi : (viewedIndexIso σ.1).inv.op ≫ f =
        ((Over.map g).map (restrictIndex f.unop σ.1)).op ≫
          (viewedIndexIso (f.unop ≫ σ.1)).inv.op := by
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      change f.unop.left ≫ 𝟙 _ = 𝟙 _ ≫ f.unop.left
      rw [Category.comp_id, Category.id_comp]
    exact (X.left.functorOfPoints.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun k ↦ X.left.functorOfPoints.map k σ.2.1) hi.symm).trans
        (X.left.functorOfPoints.map_comp_apply _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- A section of `X.left` over `T'` lies in the fiber over its structure map. -/
theorem extendBaseCounitInv_app_mem {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T' : Over S'}
    (t : X.left.functorOfPoints.obj (op T')) :
    X.hom.app (op ((Over.map g).obj (Over.mk (X.hom.app (op T') t).left)))
        (X.left.functorOfPoints.map (viewedIndexIso (X.hom.app (op T') t)).hom.op t) =
      structureIndex g (Over.mk (X.hom.app (op T') t).left) := by
  have h := ConcreteCategory.congr_hom
    (X.hom.naturality (viewedIndexIso (X.hom.app (op T') t)).hom.op) t
  change X.hom.app _ (X.left.functorOfPoints.map _ t) =
    (viewedIndexIso (X.hom.app (op T') t)).hom ≫ X.hom.app (op T') t at h
  rw [h]
  apply Over.OverMorphism.ext
  change 𝟙 T'.left ≫ (X.hom.app (op T') t).left = (X.hom.app (op T') t).left
  exact Category.id_comp _

/-- The inverse counit packages a section of `X.left` as a coproduct fiber. -/
def extendBaseCounitInv_app {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T' : Over S'}
    (t : X.left.functorOfPoints.obj (op T')) :
    (extendBasePresheaf g (restrictOverPresheaf X)).obj (op T') :=
  ⟨X.hom.app (op T') t,
    ⟨X.left.functorOfPoints.map (viewedIndexIso (X.hom.app (op T') t)).hom.op t,
      extendBaseCounitInv_app_mem X t⟩⟩

/-- The counit recovers the index of each coproduct fibre. -/
theorem extendBaseCounitHom_app_index {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T' : Over S'}
    (σ : (extendBasePresheaf g (restrictOverPresheaf X)).obj (op T')) :
    X.hom.app (op T') (extendBaseCounitHom_app X σ) = σ.1 := by
  have h := ConcreteCategory.congr_hom
    (X.hom.naturality (viewedIndexIso σ.1).inv.op) σ.2.1
  change X.hom.app (op T') (extendBaseCounitHom_app X σ) =
    (viewedIndexIso σ.1).inv ≫ X.hom.app _ σ.2.1 at h
  rw [h, σ.2.2]
  apply Over.OverMorphism.ext
  change 𝟙 T'.left ≫ σ.1.left = σ.1.left
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- Each component of the counit is injective, since it recovers both fibre coordinates. -/
theorem extendBaseCounitHom_app_injective {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T' : Over S'} :
    Function.Injective (extendBaseCounitHom_app X (T' := T')) := by
  rintro ⟨φ, s, hs⟩ ⟨ψ, t, ht⟩ h
  have hi := (extendBaseCounitHom_app_index X ⟨φ, s, hs⟩).symm.trans
    ((congrArg (fun z ↦ X.hom.app (op T') z) h).trans
      (extendBaseCounitHom_app_index X ⟨ψ, t, ht⟩))
  change φ = ψ at hi
  subst ψ
  apply congrArg (Sigma.mk φ)
  apply Subtype.ext
  have hv := congrArg (fun z ↦
    X.left.functorOfPoints.map (viewedIndexIso φ).hom.op z) h
  change X.left.functorOfPoints.map (viewedIndexIso φ).hom.op
      (X.left.functorOfPoints.map (viewedIndexIso φ).inv.op s) =
    X.left.functorOfPoints.map (viewedIndexIso φ).hom.op
      (X.left.functorOfPoints.map (viewedIndexIso φ).inv.op t) at hv
  simpa only [← types_comp_apply, ← Functor.map_comp, ← op_comp,
    Iso.hom_inv_id, op_id, Functor.map_id_apply] using hv

set_option backward.isDefEq.respectTransparency false in
/-- Extracting the section just packaged by the inverse counit returns that section. -/
theorem extendBaseCounitHom_app_inv {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) {T' : Over S'}
    (t : X.left.functorOfPoints.obj (op T')) :
    extendBaseCounitHom_app X (extendBaseCounitInv_app X t) = t := by
  change X.left.functorOfPoints.map (viewedIndexIso (X.hom.app (op T') t)).inv.op
      (X.left.functorOfPoints.map (viewedIndexIso (X.hom.app (op T') t)).hom.op t) = t
  rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The inverse counit map `X.left ⟶ j_! (restrictOver X)`. -/
def extendBaseCounitInv {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    X.left ⟶ extendBase g (restrictOver X) where
  app T' := ofHom fun t ↦ extendBaseCounitInv_app X t
  naturality := by
    intro T U f
    apply ConcreteCategory.hom_ext
    intro t
    apply extendBaseCounitHom_app_injective X
    change extendBaseCounitHom_app X (extendBaseCounitInv_app X
        (X.left.functorOfPoints.map f t)) =
      extendBaseCounitHom_app X
        ((extendBasePresheaf g (restrictOverPresheaf X)).map f (extendBaseCounitInv_app X t))
    rw [extendBaseCounitHom_app_inv]
    have hn := ConcreteCategory.congr_hom ((extendBaseCounitHom X).naturality f)
      (extendBaseCounitInv_app X t)
    change extendBaseCounitHom_app X
        ((extendBasePresheaf g (restrictOverPresheaf X)).map f (extendBaseCounitInv_app X t)) =
      X.left.functorOfPoints.map f
        (extendBaseCounitHom_app X (extendBaseCounitInv_app X t)) at hn
    rw [extendBaseCounitHom_app_inv] at hn
    exact hn.symm

set_option backward.isDefEq.respectTransparency false in
/-- The underlying isomorphism of algebraic spaces in the counit. -/
def extendBaseCounitLeftIso {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    extendBase g (restrictOver X) ≅ X.left :=
  let laws : (extendBaseCounitHom X ≫ extendBaseCounitInv X =
      𝟙 (extendBase g (restrictOver X))) ∧
      (extendBaseCounitInv X ≫ extendBaseCounitHom X = 𝟙 X.left) := by
    constructor
    · apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro σ
      apply extendBaseCounitHom_app_injective X
      exact extendBaseCounitHom_app_inv X (extendBaseCounitHom_app X σ)
    · apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro t
      exact extendBaseCounitHom_app_inv X t
  { hom := extendBaseCounitHom X
    inv := extendBaseCounitInv X
    hom_inv_id := laws.1
    inv_hom_id := laws.2 }

set_option backward.isDefEq.respectTransparency false in
/-- The counit isomorphism of algebraic spaces commutes with the structure morphisms to `S`. -/
theorem extendBaseCounitLeftIso_w {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    (extendBaseCounitLeftIso X).hom ≫ X.hom =
      ((restrictOverFunctor g ⋙ extendBaseOver g).obj X).hom := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro σ
  change X.hom.app T (X.left.functorOfPoints.map (viewedIndexIso σ.1).inv.op σ.2.1) = σ.1
  have h := ConcreteCategory.congr_hom
    (X.hom.naturality (viewedIndexIso σ.1).inv.op) σ.2.1
  change X.hom.app T (X.left.functorOfPoints.map _ σ.2.1) =
    (viewedIndexIso σ.1).inv ≫ X.hom.app _ σ.2.1 at h
  rw [h, σ.2.2]
  apply Over.OverMorphism.ext
  simp [viewedIndexIso, structureIndex]

/-- The counit isomorphism at a pair `(F', F' ⟶ S)`. -/
def extendBaseCounitAppIso {S S' : Scheme.{u}} (g : S ⟶ S')
    (X : Over (ofOver (Over.mk g))) :
    (restrictOverFunctor g ⋙ extendBaseOver g).obj X ≅ X :=
  let laws : (extendBaseCounitInv X ≫
      ((restrictOverFunctor g ⋙ extendBaseOver g).obj X).hom = X.hom) ∧
      (extendBaseCounitHom X ≫ extendBaseCounitInv X =
        𝟙 ((restrictOverFunctor g ⋙ extendBaseOver g).obj X).left) ∧
      (extendBaseCounitInv X ≫ extendBaseCounitHom X = 𝟙 X.left) := by
    refine ⟨?_, (extendBaseCounitLeftIso X).hom_inv_id,
      (extendBaseCounitLeftIso X).inv_hom_id⟩
    rw [← extendBaseCounitLeftIso_w X]
    exact (extendBaseCounitLeftIso X).inv_hom_id_assoc X.hom
  { hom := Over.homMk (extendBaseCounitHom X) (extendBaseCounitLeftIso_w X)
    inv := Over.homMk (extendBaseCounitInv X) laws.1
    hom_inv_id := by
      apply Over.OverMorphism.ext
      exact laws.2.1
    inv_hom_id := by
      apply Over.OverMorphism.ext
      exact laws.2.2 }

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the counit components. -/
theorem extendBaseCounitIso_naturality {S S' : Scheme.{u}} (g : S ⟶ S')
    {X Y : Over (ofOver (Over.mk g))} (f : X ⟶ Y) :
    (restrictOverFunctor g ⋙ extendBaseOver g).map f ≫
        (extendBaseCounitAppIso g Y).hom =
      (extendBaseCounitAppIso g X).hom ≫ f := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro σ
  exact (ConcreteCategory.congr_hom
    (f.left.naturality (viewedIndexIso σ.1).inv.op) σ.2.1).symm

/-- The counit isomorphism `restrictOverFunctor g ⋙ extendBaseOver g ≅ 𝟭`. -/
def extendBaseCounitIso {S S' : Scheme.{u}} (g : S ⟶ S') :
    restrictOverFunctor g ⋙ extendBaseOver g ≅ 𝟭 (Over (ofOver (Over.mk g))) :=
  let laws : (∀ {X Y : Over (ofOver (Over.mk g))} (f : X ⟶ Y),
      f ≫ (extendBaseCounitAppIso g Y).inv =
        (extendBaseCounitAppIso g X).inv ≫
          (restrictOverFunctor g ⋙ extendBaseOver g).map f) ∧
      (∀ X : Over (ofOver (Over.mk g)),
        (extendBaseCounitAppIso g X).hom ≫ (extendBaseCounitAppIso g X).inv =
          𝟙 ((restrictOverFunctor g ⋙ extendBaseOver g).obj X)) ∧
      (∀ X : Over (ofOver (Over.mk g)),
        (extendBaseCounitAppIso g X).inv ≫ (extendBaseCounitAppIso g X).hom = 𝟙 X) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X Y f
      apply (cancel_mono (extendBaseCounitAppIso g Y).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Iso.inv_hom_id_assoc] using
        congrArg (fun k ↦ (extendBaseCounitAppIso g X).inv ≫ k)
          (extendBaseCounitIso_naturality g f).symm
    · intro X
      exact (extendBaseCounitAppIso g X).hom_inv_id
    · intro X
      exact (extendBaseCounitAppIso g X).inv_hom_id
  { hom :=
      { app := fun X ↦ (extendBaseCounitAppIso g X).hom
        naturality := fun _ _ f ↦ extendBaseCounitIso_naturality g f }
    inv :=
      { app := fun X ↦ (extendBaseCounitAppIso g X).inv
        naturality := fun _ _ f ↦ laws.1 f }
    hom_inv_id := by
      apply NatTrans.ext
      funext X
      exact laws.2.1 X
    inv_hom_id := by
      apply NatTrans.ext
      funext X
      exact laws.2.2 X }

set_option backward.isDefEq.respectTransparency false in
/-- Let `g : S ⟶ S'` be a morphism of the big fppf site. The assignment
sending an algebraic space `F` over `S` to the pair `(j_! F, j_! F ⟶ S)`, encoded as the
object `Over.mk (extendBaseHom g F)` of `Over (ofOver (Over.mk g))`, is an equivalence
between algebraic spaces over `S` and algebraic spaces `F'` over `S'` equipped with a
morphism `F' ⟶ S` of algebraic spaces over `S'`. -/
@[stacks 04SG]
def extendBaseEquivalence {S S' : Scheme.{u}} (g : S ⟶ S') :
    AlgebraicSpace S ≌ Over (ofOver (Over.mk g)) where
  functor := extendBaseOver g
  inverse := restrictOverFunctor g
  unitIso := extendBaseUnitIso g
  counitIso := extendBaseCounitIso g
  functor_unitIso_comp := by
    intro F
    apply Over.OverMorphism.ext
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    rintro ⟨φ, s⟩
    change (⟨φ, F.functorOfPoints.map (restrictIndex (viewedIndexIso φ).inv
        (structureIndex g (Over.mk φ.left))).op
          (F.functorOfPoints.map (𝟙 _) s)⟩ :
      Σ ψ : T.unop ⟶ Over.mk g, F.functorOfPoints.obj (op (Over.mk ψ.left))) = ⟨φ, s⟩
    change (⟨φ, F.functorOfPoints.map (𝟙 _)
        (F.functorOfPoints.map (𝟙 _) s)⟩ :
      Σ ψ : T.unop ⟶ Over.mk g, F.functorOfPoints.obj (op (Over.mk ψ.left))) = ⟨φ, s⟩
    simp

/-- The forward functor of `extendBaseEquivalence g` is `extendBaseOver g`. -/
@[simp]
theorem extendBaseEquivalence_functor {S S' : Scheme.{u}} (g : S ⟶ S') :
    (extendBaseEquivalence g).functor = extendBaseOver g := by rfl

/-- The inverse functor of `extendBaseEquivalence g` is `restrictOverFunctor g`. -/
@[simp]
theorem extendBaseEquivalence_inverse {S S' : Scheme.{u}} (g : S ⟶ S') :
    (extendBaseEquivalence g).inverse = restrictOverFunctor g := by rfl

/-- On objects, the inverse of `extendBaseEquivalence g` is `restrictOver`. -/
@[simp]
theorem extendBaseEquivalence_inverse_obj {S S' : Scheme.{u}} (g : S ⟶ S')
    (X : Over (ofOver (Over.mk g))) :
    (extendBaseEquivalence g).inverse.obj X = restrictOver X := by rfl

/-- `extendBaseOver g` is an equivalence of categories. -/
instance extendBaseOver_isEquivalence {S S' : Scheme.{u}} (g : S ⟶ S') :
    (extendBaseOver g).IsEquivalence :=
  (extendBaseEquivalence g).isEquivalence_functor

end AlgebraicGeometry.AlgebraicSpace
