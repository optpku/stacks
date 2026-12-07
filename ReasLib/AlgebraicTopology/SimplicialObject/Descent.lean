module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicTopology.SimplicialObject.CartesianOver

/-!
# Degeneracy-and-cocycle data for cartesian simplicial objects

Pairs `(V, φ)` consisting of an object over `X _⦋0⦌` and an isomorphism over `X _⦋1⦌`
between the two face pullbacks, together with the degeneracy and `X _⦋2⦌` cocycle laws.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable (X : SimplicialObject C)

set_option backward.privateInPublic true in
/-- Reidentify `Over.pullback` along an equality of base morphisms. -/
private def recodePullback {A B : C} {f g : A ⟶ B} (h : f = g) :
    Over.pullback f ≅ Over.pullback g :=
  CategoryTheory.eqToIso (congrArg (fun t ↦ Over.pullback t) h)

set_option backward.privateInPublic true in
/-- Pullback of an over-object along `X.σ 0 ≫ X.δ 1`, transported to an endomorphism of `V`. -/
def degeneracyPullback {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    V ⟶ V :=
  (Over.pullbackId : Over.pullback (𝟙 (X _⦋0⦌)) ≅ 𝟭 _).inv.app V ≫
    (recodePullback (X.δ_comp_σ_succ (i := 0))).inv.app V ≫
    (Over.pullbackComp (X.σ 0) (X.δ (1 : Fin 2))).hom.app V ≫
    (Over.pullback (X.σ 0)).map φ.hom ≫
    (Over.pullbackComp (X.σ 0) (X.δ (0 : Fin 2))).inv.app V ≫
    (recodePullback (X.δ_comp_σ_self (i := 0))).hom.app V ≫
    (Over.pullbackId : Over.pullback (𝟙 (X _⦋0⦌)) ≅ 𝟭 _).hom.app V

/-- The pullback of `φ` along a 2-face `X.δ i`, as a morphism over `X _⦋2⦌`. -/
def facePullback (i : Fin 3) {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    (Over.pullback (X.δ i ≫ X.δ (1 : Fin 2))).obj V ⟶
      (Over.pullback (X.δ i ≫ X.δ (0 : Fin 2))).obj V :=
  (Over.pullbackComp (X.δ i) (X.δ (1 : Fin 2))).hom.app V ≫
    (Over.pullback (X.δ i)).map φ.hom ≫
    (Over.pullbackComp (X.δ i) (X.δ (0 : Fin 2))).inv.app V

/-- The source of the `X _⦋2⦌` cocycle, namely the pullback of `V` along `X.δ 2 ≫ X.δ 1`. -/
abbrev cocycleSource (V : Over (X _⦋0⦌)) : Over (X _⦋2⦌) :=
  (Over.pullback (X.δ (2 : Fin 3) ≫ X.δ (1 : Fin 2))).obj V

/-- The target of the `X _⦋2⦌` cocycle, namely the pullback of `V` along `X.δ 1 ≫ X.δ 0`. -/
abbrev cocycleTarget (V : Over (X _⦋0⦌)) : Over (X _⦋2⦌) :=
  (Over.pullback (X.δ (1 : Fin 3) ≫ X.δ (0 : Fin 2))).obj V

set_option backward.privateInPublic true in
/-- `(X.δ 1)*φ` transported to a morphism `cocycleSource V ⟶ cocycleTarget V`. -/
def cocycleLeft {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    cocycleSource X V ⟶ cocycleTarget X V :=
  (recodePullback (X.δ_comp_δ_self (i := (1 : Fin 2))).symm).hom.app V ≫
    facePullback X 1 φ

set_option backward.privateInPublic true in
/-- `(X.δ 0)*φ ∘ (X.δ 2)*φ` transported to a morphism `cocycleSource V ⟶ cocycleTarget V`. -/
def cocycleRight {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    cocycleSource X V ⟶ cocycleTarget X V :=
  facePullback X 2 φ ≫
    (recodePullback
      (X.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _))).hom.app V ≫
    facePullback X 0 φ ≫
    (recodePullback
      (X.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl).symm).hom.app V

/-- Degree-zero objects with a face-pullback isomorphism satisfying degeneracy and cocycle. -/
def CartesianDatum :=
  { datum : (V : Over (X _⦋0⦌)) ×
      ((Over.pullback (X.δ (1 : Fin 2))).obj V ≅
        (Over.pullback (X.δ (0 : Fin 2))).obj V) //
    degeneracyPullback X datum.2 = 𝟙 datum.1 ∧
      cocycleLeft X datum.2 = cocycleRight X datum.2 }

namespace CartesianDatum

variable {X}

/-- The underlying object over degree zero of a descent datum. -/
def schemeOver (D : CartesianDatum X) : Over (X _⦋0⦌) := D.val.1

/-- The isomorphism from the first-face pullback to the zeroth-face pullback. -/
def iso (D : CartesianDatum X) :
    (Over.pullback (X.δ (1 : Fin 2))).obj D.schemeOver ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj D.schemeOver := D.val.2

/-- The face comparison restricts to the identity along the zeroth degeneracy. -/
def degeneracy (D : CartesianDatum X) :
    degeneracyPullback X D.iso = 𝟙 D.schemeOver := D.property.1

/-- The face comparison satisfies the degree-two cocycle equation. -/
def cocycle (D : CartesianDatum X) :
    cocycleLeft X D.iso = cocycleRight X D.iso := D.property.2

/-- Construct descent data from an object, a face isomorphism and its two laws. -/
def ofPullbackIso (V : Over (X _⦋0⦌))
    (e : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V)
    (hdeg : degeneracyPullback X e = 𝟙 V)
    (hcyc : cocycleLeft X e = cocycleRight X e) : CartesianDatum X :=
  ⟨⟨V, e⟩, hdeg, hcyc⟩

/-- The defining degeneracy and cocycle laws of a descent datum. -/
theorem spec (D : CartesianDatum X) :
    degeneracyPullback X D.iso = 𝟙 D.schemeOver ∧
      cocycleLeft X D.iso = cocycleRight X D.iso := D.property

/-- Morphisms of descent data are over-maps commuting with the face isomorphisms. -/
def Hom (D E : CartesianDatum X) :=
  { left : D.schemeOver ⟶ E.schemeOver //
    (Over.pullback (X.δ (1 : Fin 2))).map left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map left }

/-- The underlying over-map of a morphism of descent data. -/
def Hom.left {D E : CartesianDatum X} (f : Hom D E) :
    D.schemeOver ⟶ E.schemeOver := f.val

/-- The underlying over-map commutes with the face isomorphisms. -/
def Hom.comm {D E : CartesianDatum X} (f : Hom D E) :
    (Over.pullback (X.δ (1 : Fin 2))).map f.left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map f.left := f.property

/-- Construct a morphism of descent data from a compatible over-map. -/
def homMk {D E : CartesianDatum X} (left : D.schemeOver ⟶ E.schemeOver)
    (comm : (Over.pullback (X.δ (1 : Fin 2))).map left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map left) : Hom D E :=
  ⟨left, comm⟩

/-- Identity over-maps commute with the face isomorphism. -/
theorem Hom.id_comm (D : CartesianDatum X) :
    (Over.pullback (X.δ (1 : Fin 2))).map (𝟙 D.schemeOver) ≫ D.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map (𝟙 D.schemeOver) := by simp

/-- The identity morphism of descent data. -/
def Hom.id (D : CartesianDatum X) : Hom D D :=
  homMk (𝟙 D.schemeOver) (Hom.id_comm D)

/-- Composites of compatible over-maps commute with the face isomorphisms. -/
theorem Hom.comp_comm {D E F : CartesianDatum X} (f : Hom D E) (g : Hom E F) :
    (Over.pullback (X.δ (1 : Fin 2))).map (f.left ≫ g.left) ≫ F.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map (f.left ≫ g.left) := by
  simp only [Functor.map_comp]
  rw [Category.assoc]
  rw [g.comm]
  rw [← Category.assoc]
  rw [f.comm]
  rw [Category.assoc]

/-- Composition of morphisms of descent data. -/
def Hom.comp {D E F : CartesianDatum X} (f : Hom D E) (g : Hom E F) : Hom D F :=
  homMk (f.left ≫ g.left) (Hom.comp_comm f g)

/-- The underlying map of a constructed descent morphism is its supplied over-map. -/
theorem homMk_left {D E : CartesianDatum X} (left : D.schemeOver ⟶ E.schemeOver)
    (comm : (Over.pullback (X.δ (1 : Fin 2))).map left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map left) :
    (homMk left comm).left = left := rfl

/-- Identity is a left unit for descent morphism composition. -/
theorem Hom.id_comp {D E : CartesianDatum X} (f : Hom D E) :
    Hom.comp (Hom.id D) f = f := by
  apply Subtype.ext
  change (𝟙 D.schemeOver ≫ f.left) = f.left
  simp

/-- Identity is a right unit for descent morphism composition. -/
theorem Hom.comp_id {D E : CartesianDatum X} (f : Hom D E) :
    Hom.comp f (Hom.id E) = f := by
  apply Subtype.ext
  change (f.left ≫ 𝟙 E.schemeOver) = f.left
  simp

/-- Composition of descent morphisms is associative. -/
theorem Hom.assoc {D E F G : CartesianDatum X}
    (f : Hom D E) (g : Hom E F) (h : Hom F G) :
    Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h) := by
  apply Subtype.ext
  change ((f.left ≫ g.left) ≫ h.left) = f.left ≫ g.left ≫ h.left
  simp [Category.assoc]

/-- The category of degree-zero objects with compatible face isomorphisms. -/
instance category : Category.{v} (CartesianDatum X) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- Compatibility with the face isomorphisms also holds for their inverses. -/
theorem Hom.inv_comm {D E : CartesianDatum X} (f : D ⟶ E) :
    (Over.pullback (X.δ (0 : Fin 2))).map f.left ≫ E.iso.inv =
      D.iso.inv ≫ (Over.pullback (X.δ (1 : Fin 2))).map f.left := by
  apply (cancel_mono E.iso.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [f.comm, Iso.inv_hom_id_assoc]

/-- The last-vertex operator `X(τ^n_n) : X.obj (op n) ⟶ X _⦋0⦌`. -/
def vertexMap (n : SimplexCategory) : X.obj (op n) ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n (Fin.last n.len)).op

/-- The edge operator `X(τ^m_{β(n)m}) : X.obj (op m) ⟶ X _⦋1⦌`. -/
def edgeMap {n m : SimplexCategory} (β : n ⟶ m) : X.obj (op m) ⟶ X _⦋1⦌ :=
  X.map (SimplexCategory.mkOfLe (β.toOrderHom (Fin.last n.len)) (Fin.last m.len)
      (Fin.le_last _)).op

omit [HasPullbacks C] in
/-- The last vertex in degree zero acts as the identity. -/
theorem vertexMap_zero : vertexMap (X := X) ⦋0⦌ = 𝟙 (X _⦋0⦌) := by
  simp [vertexMap, Fin.last_zero]

omit [HasPullbacks C] in
/-- The zeroth face of the selected edge is its last vertex. -/
theorem edgeMap_comp_δ_zero {n m : SimplexCategory} (β : n ⟶ m) :
    edgeMap (X := X) β ≫ X.δ (0 : Fin 2) = vertexMap m := by
  change X.map _ ≫ X.map _ = X.map _
  rw [← X.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Hom.ext_zero_left
  rfl

omit [HasPullbacks C] in
/-- The first face of the selected edge is the image of the source's last vertex. -/
theorem edgeMap_comp_δ_one {n m : SimplexCategory} (β : n ⟶ m) :
    edgeMap (X := X) β ≫ X.δ (1 : Fin 2) = X.map β.op ≫ vertexMap n := by
  change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
  rw [← X.map_comp, ← X.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Hom.ext_zero_left
  rfl

/-- The reconstructed degree-`n` object `X_n ×_{X(τ^n_n)} V`. -/
abbrev objAt (D : CartesianDatum X) (n : SimplexCategoryᵒᵖ) : C :=
  pullback (vertexMap n.unop) D.schemeOver.hom

/-- Commutativity witness for the map from `objAt D (op m)` into the `δ 0` face pullback. -/
theorem toFace_w (D : CartesianDatum X) {n m : SimplexCategory} (β : n ⟶ m) :
    pullback.snd (vertexMap m) D.schemeOver.hom ≫ D.schemeOver.hom =
      (pullback.fst (vertexMap m) D.schemeOver.hom ≫ edgeMap β) ≫
        X.δ (0 : Fin 2) := by
  rw [Category.assoc, edgeMap_comp_δ_zero]
  exact pullback.condition.symm

/-- The comparison `Y_m ⟶ V ×_{X_0, X.δ 0} X_1` used to apply `φ.inv`. -/
def toFace (D : CartesianDatum X) {n m : SimplexCategory} (β : n ⟶ m) :
    objAt D (op m) ⟶ ((Over.pullback (X.δ (0 : Fin 2))).obj D.schemeOver).left :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ edgeMap β) (toFace_w D β)

/-- `toFace` projects to `V` by `pullback.snd`. -/
theorem toFace_fst (D : CartesianDatum X) {n m : SimplexCategory} (β : n ⟶ m) :
    toFace D β ≫ pullback.fst D.schemeOver.hom (X.δ (0 : Fin 2)) =
      pullback.snd (vertexMap m) D.schemeOver.hom := by
  apply pullback.lift_fst

set_option backward.isDefEq.respectTransparency false in
/-- Commutativity witness for the reconstructed simplicial operator `Y(β)`. -/
theorem mapSimplex_w (D : CartesianDatum X) {n m : SimplexCategory} (β : n ⟶ m) :
    (pullback.fst (vertexMap m) D.schemeOver.hom ≫ X.map β.op) ≫
        vertexMap n =
      (toFace D β ≫ D.iso.inv.left ≫ pullback.fst D.schemeOver.hom (X.δ (1 : Fin 2))) ≫
        D.schemeOver.hom := by
  have hw := Over.w D.iso.inv
  change D.iso.inv.left ≫ pullback.snd _ _ = pullback.snd _ _ at hw
  simp only [Category.assoc]
  rw [pullback.condition, ← Category.assoc D.iso.inv.left, hw]
  dsimp [toFace]
  simp only [pullback.lift_snd_assoc, Category.assoc, edgeMap_comp_δ_one]

/-- The reconstructed operator `Y(β) : Y_m ⟶ Y_n`, as the pullback of `φ.inv` along
`X(τ^m_{β(n)m})` followed by projection to `Y_n`. -/
def mapSimplex (D : CartesianDatum X) {n m : SimplexCategory} (β : n ⟶ m) :
    objAt D (op m) ⟶ objAt D (op n) :=
  pullback.lift (pullback.fst _ _ ≫ X.map β.op)
    (toFace D β ≫ D.iso.inv.left ≫ pullback.fst _ _) (mapSimplex_w D β)

/-- `mapSimplex` projects to `X_n` by `X.map β.op`. -/
theorem mapSimplex_fst (D : CartesianDatum X) {n m : SimplexCategory} (β : n ⟶ m) :
    mapSimplex D β ≫ pullback.fst (vertexMap n) D.schemeOver.hom =
      pullback.fst (vertexMap m) D.schemeOver.hom ≫ X.map β.op := by
  apply pullback.lift_fst

/-- Reconstruction sends the identity simplex operator to the identity. -/
theorem mapSimplex_id (D : CartesianDatum X) (n : SimplexCategoryᵒᵖ) :
    mapSimplex D (𝟙 n).unop = 𝟙 (objAt D n) := sorry

/-- Reconstruction respects contravariant composition of simplex operators. -/
theorem mapSimplex_comp (D : CartesianDatum X) {n m k : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (g : m ⟶ k) :
    mapSimplex D (f ≫ g).unop = mapSimplex D f.unop ≫ mapSimplex D g.unop := sorry

/-- The reconstructed simplicial object has last-vertex pullbacks as its degrees. -/
def ofDatumObj (D : CartesianDatum X) : SimplicialObject C where
  obj n := objAt D n
  map f := mapSimplex D f.unop
  map_id := mapSimplex_id D
  map_comp := mapSimplex_comp D

/-- Each reconstructed degree is the pullback along its last vertex. -/
theorem ofDatumObj_obj (D : CartesianDatum X) (n : SimplexCategoryᵒᵖ) :
    (ofDatumObj D).obj n = objAt D n := rfl

/-- The last-vertex pullback projections form a natural transformation. -/
theorem ofDatumHom_naturality (D : CartesianDatum X) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) :
    (ofDatumObj D).map f ≫ pullback.fst (vertexMap m.unop) D.schemeOver.hom =
      pullback.fst (vertexMap n.unop) D.schemeOver.hom ≫ X.map f := by
  exact mapSimplex_fst D f.unop

/-- The reconstructed structure morphism has pullback projections as components. -/
def ofDatumHom (D : CartesianDatum X) : ofDatumObj D ⟶ X where
  app n := pullback.fst (vertexMap n.unop) D.schemeOver.hom
  naturality := fun {_ _} β ↦ ofDatumHom_naturality D β

/-- Components of the reconstructed structure morphism are the base projections. -/
theorem ofDatumHom_app (D : CartesianDatum X) (n : SimplexCategoryᵒᵖ) :
    (ofDatumHom D).app n = pullback.fst (vertexMap n.unop) D.schemeOver.hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed structure morphism is cartesian for every simplex operator. -/
theorem ofDatumHom_isCartesian (D : CartesianDatum X) : IsCartesian (ofDatumHom D) := by
  apply (isCartesian_iff (ofDatumHom D)).mpr
  intro n m β
  have hface : IsPullback
      (pullback.fst (vertexMap m) D.schemeOver.hom) (toFace D β)
      (edgeMap β) (pullback.snd D.schemeOver.hom (X.δ (0 : Fin 2))) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback D.schemeOver.hom
      (X.δ (0 : Fin 2))).flip
    · simpa only [toFace_fst, edgeMap_comp_δ_zero] using
        IsPullback.of_hasPullback (vertexMap (X := X) m) D.schemeOver.hom
    · simp only [toFace, pullback.lift_snd]
  have hiso : IsPullback
      (pullback.snd D.schemeOver.hom (X.δ (0 : Fin 2))) D.iso.inv.left
      (𝟙 (X _⦋1⦌)) (pullback.snd D.schemeOver.hom (X.δ (1 : Fin 2))) :=
    IsPullback.of_vert_isIso ⟨by
      rw [Category.comp_id]
      exact (Over.w D.iso.inv).symm⟩
  have htotal := (hface.paste_vert hiso).paste_vert
    (IsPullback.of_hasPullback D.schemeOver.hom (X.δ (1 : Fin 2))).flip
  simp only [Category.comp_id, Category.assoc, edgeMap_comp_δ_one] at htotal
  change IsPullback (pullback.fst (vertexMap m) D.schemeOver.hom)
    (mapSimplex D β) (X.map β.op) (pullback.fst (vertexMap n) D.schemeOver.hom)
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback
    (vertexMap (X := X) n) D.schemeOver.hom)
  · simpa only [mapSimplex, pullback.lift_snd] using htotal
  · exact (mapSimplex_fst D β).symm

/-- The reconstruction bundled as an object cartesian over the simplicial base. -/
def ofDatumObjOver (D : CartesianDatum X) : CartesianOver X :=
  CartesianOver.ofHom (ofDatumHom D) (ofDatumHom_isCartesian D)

/-- A compatible over-map gives a commutative square on last-vertex pullbacks. -/
theorem ofDatumMap_w {D E : CartesianDatum X} (f : D ⟶ E) (n : SimplexCategoryᵒᵖ) :
    pullback.fst (vertexMap n.unop) D.schemeOver.hom ≫ vertexMap n.unop =
      (pullback.snd (vertexMap n.unop) D.schemeOver.hom ≫ f.left.left) ≫
        E.schemeOver.hom := by
  rw [Category.assoc, Over.w f.left]
  exact pullback.condition

/-- The degreewise reconstructed map is the canonical lift of the given over-map. -/
def ofDatumMapApp {D E : CartesianDatum X} (f : D ⟶ E) (n : SimplexCategoryᵒᵖ) :
    (ofDatumObj D).obj n ⟶ (ofDatumObj E).obj n :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left.left) (ofDatumMap_w f n)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison to the zeroth-face pullback is natural in compatible over-maps. -/
theorem toFace_naturality {D E : CartesianDatum X} (f : D ⟶ E)
    {n m : SimplexCategory} (β : n ⟶ m) :
    toFace D β ≫ ((Over.pullback (X.δ (0 : Fin 2))).map f.left).left =
      ofDatumMapApp f (op m) ≫ toFace E β := by
  apply pullback.hom_ext <;>
    simp [toFace, ofDatumMapApp, Over.pullback_map_left, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise reconstructed maps are natural in simplex operators. -/
theorem ofDatumMap_naturality {D E : CartesianDatum X} (f : D ⟶ E)
    {n m : SimplexCategoryᵒᵖ} (β : n ⟶ m) :
    (ofDatumObj D).map β ≫ ofDatumMapApp f m =
      ofDatumMapApp f n ≫ (ofDatumObj E).map β := by
  change mapSimplex D β.unop ≫ ofDatumMapApp f m =
    ofDatumMapApp f n ≫ mapSimplex E β.unop
  apply pullback.hom_ext
  · simp [mapSimplex, ofDatumMapApp, Category.assoc]
  · have h := congrArg (fun k ↦ k.left ≫
        pullback.fst E.schemeOver.hom (X.δ (1 : Fin 2))) (Hom.inv_comm f)
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left,
      pullback.lift_fst] at h
    simp only [Category.assoc, mapSimplex, ofDatumMapApp,
      pullback.lift_snd, pullback.lift_snd_assoc]
    change toFace D β.unop ≫ D.iso.inv.left ≫ pullback.fst _ _ ≫ f.left.left =
      ofDatumMapApp f n ≫ toFace E β.unop ≫ E.iso.inv.left ≫ pullback.fst _ _
    rw [← Category.assoc (ofDatumMapApp f n), ← toFace_naturality f β.unop]
    simpa only [Category.assoc, Over.pullback_map_left] using
      congrArg (fun k ↦ toFace D β.unop ≫ k) h.symm

/-- A compatible over-map reconstructs to a map of simplicial objects. -/
def ofDatumMap {D E : CartesianDatum X} (f : D ⟶ E) : ofDatumObj D ⟶ ofDatumObj E where
  app := ofDatumMapApp f
  naturality := fun {_ _} β ↦ ofDatumMap_naturality f β

/-- The reconstructed map lies over the identity of the simplicial base. -/
theorem ofDatumMap_over {D E : CartesianDatum X} (f : D ⟶ E) :
    ofDatumMap f ≫ ofDatumHom E = ofDatumHom D := by
  ext n
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction of the identity descent morphism is the identity over-map. -/
theorem ofDatum_map_id (D : CartesianDatum X) :
    (InducedCategory.homMk (Over.homMk (ofDatumMap (𝟙 D)) (ofDatumMap_over (𝟙 D))) :
      ofDatumObjOver D ⟶ ofDatumObjOver D) = 𝟙 (ofDatumObjOver D) := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext n
  change ofDatumMapApp (Hom.id D) n = 𝟙 (objAt D n)
  dsimp [ofDatumMapApp, Hom.id, homMk, Hom.left]
  apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction preserves composition of descent morphisms. -/
theorem ofDatum_map_comp {D E F : CartesianDatum X} (f : D ⟶ E) (g : E ⟶ F) :
    (InducedCategory.homMk (Over.homMk (ofDatumMap (f ≫ g)) (ofDatumMap_over (f ≫ g))) :
      ofDatumObjOver D ⟶ ofDatumObjOver F) =
      (InducedCategory.homMk (Over.homMk (ofDatumMap f) (ofDatumMap_over f)) :
        ofDatumObjOver D ⟶ ofDatumObjOver E) ≫
      (InducedCategory.homMk (Over.homMk (ofDatumMap g) (ofDatumMap_over g)) :
        ofDatumObjOver E ⟶ ofDatumObjOver F) := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext n
  change ofDatumMapApp (Hom.comp f g) n = ofDatumMapApp f n ≫ ofDatumMapApp g n
  dsimp [ofDatumMapApp, Hom.comp, homMk, Hom.left]
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- The functor reconstructing cartesian simplicial objects from descent data. -/
def ofDatum : CartesianDatum X ⥤ CartesianOver X where
  obj := ofDatumObjOver
  map f := InducedCategory.homMk (Over.homMk (ofDatumMap f) (ofDatumMap_over f))
  map_id := ofDatum_map_id
  map_comp := ofDatum_map_comp

/-- The reconstruction functor has the stated object assignment. -/
theorem ofDatum_obj (D : CartesianDatum X) :
    ofDatum.obj D = ofDatumObjOver D := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical face-square comparison is a morphism over degree one. -/
theorem cartesianFaceIso_over {Y : SimplicialObject C} (a : Y ⟶ X)
    (ha : IsCartesian a) (i : Fin 2) :
    (pullbackSymmetry (a.app (op ⦋0⦌)) (X.δ i) ≪≫
      (ha.isPullback (SimplexCategory.δ i)).isoPullback.symm).hom ≫ a.app (op ⦋1⦌) =
      ((Over.pullback (X.δ i)).obj (Over.mk (a.app (op ⦋0⦌)))).hom := by
  change ((pullbackSymmetry _ _).hom ≫
    (ha.isPullback (SimplexCategory.δ i)).isoPullback.inv) ≫ a.app (op ⦋1⦌) =
      pullback.snd _ _
  simp

/-- The canonical face comparison of a cartesian morphism is an isomorphism over degree one. -/
def cartesianFaceIso {Y : SimplicialObject C} (a : Y ⟶ X) (ha : IsCartesian a) (i : Fin 2) :
    (Over.pullback (X.δ i)).obj (Over.mk (a.app (op ⦋0⦌))) ≅ Over.mk (a.app (op ⦋1⦌)) :=
  Over.isoMk (pullbackSymmetry (a.app (op ⦋0⦌)) (X.δ i) ≪≫
    (ha.isPullback (SimplexCategory.δ i)).isoPullback.symm) (cartesianFaceIso_over a ha i)

/-- The underlying face comparison is the canonical chosen-pullback comparison. -/
theorem cartesianFaceIso_hom_left {Y : SimplicialObject C} (a : Y ⟶ X)
    (ha : IsCartesian a) (i : Fin 2) :
    (cartesianFaceIso a ha i).hom.left =
      (pullbackSymmetry (a.app (op ⦋0⦌)) (X.δ i) ≪≫
        (ha.isPullback (SimplexCategory.δ i)).isoPullback.symm).hom := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical face comparison projects to the face operator on its source. -/
@[reassoc]
theorem cartesianFaceIso_hom_left_comp_δ {Y : SimplicialObject C} (a : Y ⟶ X)
    (ha : IsCartesian a) (i : Fin 2) :
    (cartesianFaceIso a ha i).hom.left ≫ Y.map (SimplexCategory.δ i).op =
      pullback.fst (a.app (op ⦋0⦌)) (X.δ i) := by
  simp only [cartesianFaceIso_hom_left, Iso.trans_hom, Iso.symm_hom, δ,
    Category.assoc, IsPullback.isoPullback_inv_snd, pullbackSymmetry_hom_comp_snd]

/-- The canonical face comparison restricts to the identity along degeneracy. -/
theorem toDatumObj_degeneracy (Y : CartesianOver X) :
    degeneracyPullback X (cartesianFaceIso Y.obj.hom Y.property 1 ≪≫
      (cartesianFaceIso Y.obj.hom Y.property 0).symm) =
      𝟙 (Over.mk (Y.obj.hom.app (op ⦋0⦌))) := sorry

/-- The canonical face comparison satisfies the degree-two cocycle equation. -/
theorem toDatumObj_cocycle (Y : CartesianOver X) :
    cocycleLeft X (cartesianFaceIso Y.obj.hom Y.property 1 ≪≫
      (cartesianFaceIso Y.obj.hom Y.property 0).symm) =
    cocycleRight X (cartesianFaceIso Y.obj.hom Y.property 1 ≪≫
      (cartesianFaceIso Y.obj.hom Y.property 0).symm) := sorry

/-- Extract the degree-zero object and its canonical face comparison. -/
def toDatumObj (Y : CartesianOver X) : CartesianDatum X :=
  ofPullbackIso (Over.mk (Y.obj.hom.app (op ⦋0⦌)))
    (cartesianFaceIso Y.obj.hom Y.property 1 ≪≫
      (cartesianFaceIso Y.obj.hom Y.property 0).symm)
    (toDatumObj_degeneracy Y) (toDatumObj_cocycle Y)

/-- The extracted object over degree zero is the original degree-zero object. -/
theorem toDatumObj_schemeOver (Y : CartesianOver X) :
    (toDatumObj Y).schemeOver = Over.mk (Y.obj.hom.app (op ⦋0⦌)) := rfl

/-- The degree-zero component of an over-map commutes with the base morphisms. -/
theorem toDatumMap_over {Y Z : CartesianOver X} (f : Y ⟶ Z) :
    f.hom.left.app (op ⦋0⦌) ≫ Z.obj.hom.app (op ⦋0⦌) =
      Y.obj.hom.app (op ⦋0⦌) := by
  exact congrArg (fun α ↦ α.app (op ⦋0⦌)) f.hom.w

/-- Extract the degree-zero over-map from a morphism of cartesian simplicial objects. -/
def toDatumMapOver {Y Z : CartesianOver X} (f : Y ⟶ Z) :
    (toDatumObj Y).schemeOver ⟶ (toDatumObj Z).schemeOver :=
  Over.homMk (f.hom.left.app (op ⦋0⦌)) (toDatumMap_over f)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical face comparisons are natural in cartesian simplicial over-maps. -/
theorem cartesianFaceIso_naturality {Y Z : CartesianOver X} (f : Y ⟶ Z) (i : Fin 2) :
    (Over.pullback (X.δ i)).map (toDatumMapOver f) ≫
        (cartesianFaceIso Z.obj.hom Z.property i).hom =
      (cartesianFaceIso Y.obj.hom Y.property i).hom ≫
        Over.homMk (V := Over.mk (Z.obj.hom.app (op ⦋1⦌)))
          (f.hom.left.app (op ⦋1⦌))
          (congrArg (fun α ↦ α.app (op ⦋1⦌)) f.hom.w) := by
  have hw : f.hom.left.app (op ⦋1⦌) ≫ Z.obj.hom.app (op ⦋1⦌) =
      Y.obj.hom.app (op ⦋1⦌) := congrArg (fun α ↦ α.app (op ⦋1⦌)) f.hom.w
  have hn := (f.hom.left.naturality (SimplexCategory.δ i).op).symm
  have hY : (cartesianFaceIso Y.obj.hom Y.property i).hom.left ≫
      Y.obj.hom.app (op ⦋1⦌) = pullback.snd _ _ := Over.w _
  have hZ : (cartesianFaceIso Z.obj.hom Z.property i).hom.left ≫
      Z.obj.hom.app (op ⦋1⦌) = pullback.snd _ _ := Over.w _
  apply Over.OverMorphism.ext
  apply (IsCartesian.isPullback Z.property (SimplexCategory.δ i)).hom_ext
  · simp only [Over.comp_left, Over.homMk_left, Category.assoc, hw, hY, hZ]
    exact Over.w ((Over.pullback (X.δ i)).map (toDatumMapOver f))
  · simp only [Over.comp_left, Over.homMk_left, Category.assoc, hn,
      cartesianFaceIso_hom_left_comp_δ, cartesianFaceIso_hom_left_comp_δ_assoc, Over.pullback_map_left,
      pullback.lift_fst, toDatumMapOver, Over.homMk_left]
    exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero over-maps commute with the extracted face isomorphisms. -/
theorem toDatumMap_comm {Y Z : CartesianOver X} (f : Y ⟶ Z) :
    (Over.pullback (X.δ (1 : Fin 2))).map (toDatumMapOver f) ≫ (toDatumObj Z).iso.hom =
      (toDatumObj Y).iso.hom ≫
        (Over.pullback (X.δ (0 : Fin 2))).map (toDatumMapOver f) := by
  change (Over.pullback (X.δ (1 : Fin 2))).map (toDatumMapOver f) ≫
      ((cartesianFaceIso Z.obj.hom Z.property 1).hom ≫
        (cartesianFaceIso Z.obj.hom Z.property 0).inv) =
    ((cartesianFaceIso Y.obj.hom Y.property 1).hom ≫
      (cartesianFaceIso Y.obj.hom Y.property 0).inv) ≫
        (Over.pullback (X.δ (0 : Fin 2))).map (toDatumMapOver f)
  apply (cancel_mono (cartesianFaceIso Z.obj.hom Z.property 0).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cartesianFaceIso_naturality f 1]
  rw [cartesianFaceIso_naturality f 0, Iso.inv_hom_id_assoc]

/-- Extract a compatible descent morphism from a cartesian simplicial over-map. -/
def toDatumMap {Y Z : CartesianOver X} (f : Y ⟶ Z) : toDatumObj Y ⟶ toDatumObj Z :=
  homMk (toDatumMapOver f) (toDatumMap_comm f)

/-- Degree-zero extraction preserves identities. -/
theorem toDatum_map_id (Y : CartesianOver X) :
    toDatumMap (𝟙 Y) = 𝟙 (toDatumObj Y) := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  rfl

/-- Degree-zero extraction preserves composition. -/
theorem toDatum_map_comp {Y Z W : CartesianOver X} (f : Y ⟶ Z) (g : Z ⟶ W) :
    toDatumMap (f ≫ g) = toDatumMap f ≫ toDatumMap g := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  rfl

/-- The functor extracting descent data from cartesian simplicial objects. -/
def toDatum : CartesianOver X ⥤ CartesianDatum X where
  obj := toDatumObj
  map := toDatumMap
  map_id := toDatum_map_id
  map_comp := toDatum_map_comp

/-- Extraction has the stated object assignment. -/
theorem toDatum_obj (Y : CartesianOver X) : toDatum.obj Y = toDatumObj Y := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Last-vertex pullback comparisons commute with every simplex operator. -/
theorem unitAppIso_naturality (Y : CartesianOver X) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) :
    Y.obj.left.map f ≫
      (IsCartesian.isPullback Y.property
        (SimplexCategory.const ⦋0⦌ m.unop (Fin.last m.unop.len))).isoPullback.hom =
    (IsCartesian.isPullback Y.property
        (SimplexCategory.const ⦋0⦌ n.unop (Fin.last n.unop.len))).isoPullback.hom ≫
      (ofDatumObj (toDatumObj Y)).map f := by
  have hvfst (k : SimplexCategoryᵒᵖ) :
      (IsCartesian.isPullback Y.property
        (SimplexCategory.const ⦋0⦌ k.unop (Fin.last k.unop.len))).isoPullback.hom ≫
        pullback.fst (vertexMap k.unop) (toDatumObj Y).schemeOver.hom =
        Y.obj.hom.app k := IsPullback.isoPullback_hom_fst _
  have hvsnd (k : SimplexCategoryᵒᵖ) :
      (IsCartesian.isPullback Y.property
        (SimplexCategory.const ⦋0⦌ k.unop (Fin.last k.unop.len))).isoPullback.hom ≫
        pullback.snd (vertexMap k.unop) (toDatumObj Y).schemeOver.hom =
        vertexMap (X := Y.obj.left) k.unop := IsPullback.isoPullback_hom_snd _
  have hinv : (toDatumObj Y).iso.inv.left =
      (cartesianFaceIso Y.obj.hom Y.property 0).hom.left ≫
        (cartesianFaceIso Y.obj.hom Y.property 1).inv.left := rfl
  have hface (i : Fin 2) :
      (cartesianFaceIso Y.obj.hom Y.property i).inv.left ≫
        pullback.fst (Y.obj.hom.app (op ⦋0⦌)) (X.δ i) = Y.obj.left.δ i := by
    apply (cancel_epi (cartesianFaceIso Y.obj.hom Y.property i).hom.left).mp
    simp only [← Category.assoc, ← Over.comp_left, Iso.hom_inv_id,
      Over.id_left, Category.id_comp]
    exact (cartesianFaceIso_hom_left_comp_δ Y.obj.hom Y.property i).symm
  have hedge :
      (IsCartesian.isPullback Y.property
        (SimplexCategory.const ⦋0⦌ n.unop (Fin.last n.unop.len))).isoPullback.hom ≫
        toFace (toDatumObj Y) f.unop ≫
          (cartesianFaceIso Y.obj.hom Y.property 0).hom.left =
        edgeMap (X := Y.obj.left) f.unop := by
    apply (IsCartesian.isPullback Y.property (SimplexCategory.δ (0 : Fin 2))).hom_ext
    · have hw : (cartesianFaceIso Y.obj.hom Y.property 0).hom.left ≫
          Y.obj.hom.app (op ⦋1⦌) =
          pullback.snd (Y.obj.hom.app (op ⦋0⦌)) (X.δ (0 : Fin 2)) := Over.w _
      rw [Category.assoc, Category.assoc, hw]
      change _ ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, ← Category.assoc,
        hvfst]
      exact (Y.obj.hom.naturality _).symm
    · rw [Category.assoc, Category.assoc, cartesianFaceIso_hom_left_comp_δ]
      change _ ≫ toFace (toDatumObj Y) f.unop ≫
        pullback.fst (toDatumObj Y).schemeOver.hom (X.δ (0 : Fin 2)) = _
      rw [toFace_fst, hvsnd]
      exact (edgeMap_comp_δ_zero (X := Y.obj.left) f.unop).symm
  change Y.obj.left.map f ≫ _ =
    _ ≫ mapSimplex (toDatumObj Y) f.unop
  apply pullback.hom_ext
  · change (Y.obj.left.map f ≫ _) ≫
        pullback.fst (vertexMap m.unop) (toDatumObj Y).schemeOver.hom =
      (_ ≫ mapSimplex (toDatumObj Y) f.unop) ≫
        pullback.fst (vertexMap m.unop) (toDatumObj Y).schemeOver.hom
    rw [Category.assoc, hvfst,
      Category.assoc, mapSimplex_fst, reassoc_of% (hvfst n)]
    exact Y.obj.hom.naturality f
  · change (Y.obj.left.map f ≫ _) ≫
        pullback.snd (vertexMap m.unop) (toDatumObj Y).schemeOver.hom =
      (_ ≫ mapSimplex (toDatumObj Y) f.unop) ≫
        pullback.snd (vertexMap m.unop) (toDatumObj Y).schemeOver.hom
    rw [Category.assoc, hvsnd,
      Category.assoc]
    simp only [mapSimplex, pullback.lift_snd]
    rw [hinv, Category.assoc]
    change Y.obj.left.map f ≫ vertexMap (X := Y.obj.left) m.unop =
      _ ≫ toFace (toDatumObj Y) f.unop ≫
        (cartesianFaceIso Y.obj.hom Y.property 0).hom.left ≫
          (cartesianFaceIso Y.obj.hom Y.property 1).inv.left ≫ _
    have hface' : (cartesianFaceIso Y.obj.hom Y.property 1).inv.left ≫
        pullback.fst (toDatumObj Y).schemeOver.hom (X.δ (1 : Fin 2)) =
        Y.obj.left.δ 1 := hface 1
    rw [hface', reassoc_of% hedge]
    exact (edgeMap_comp_δ_one (X := Y.obj.left) f.unop).symm

/-- The original cartesian object is canonically isomorphic to its last-vertex reconstruction. -/
def unitAppIso (Y : CartesianOver X) : Y.obj.left ≅ ofDatumObj (toDatumObj Y) :=
  NatIso.ofComponents (fun n ↦ (IsCartesian.isPullback Y.property
    (SimplexCategory.const ⦋0⦌ n.unop (Fin.last n.unop.len))).isoPullback)
    (unitAppIso_naturality Y)

/-- Each unit component is the canonical comparison of the last-vertex pullback square. -/
theorem unitAppIso_app (Y : CartesianOver X) (n : SimplexCategoryᵒᵖ) :
    (unitAppIso Y).app n = (IsCartesian.isPullback Y.property
      (SimplexCategory.const ⦋0⦌ n.unop (Fin.last n.unop.len))).isoPullback := rfl

/-- The canonical reconstruction comparison lies over the simplicial base. -/
theorem unitApp_over (Y : CartesianOver X) :
    (unitAppIso Y).hom ≫ ofDatumHom (toDatumObj Y) = Y.obj.hom := by
  ext n
  exact IsPullback.isoPullback_hom_fst _

/-- The unit comparison lifted to the category of cartesian objects over the base. -/
def unitApp (Y : CartesianOver X) : Y ≅ ofDatum.obj (toDatum.obj Y) :=
  InducedCategory.isoMk (Over.isoMk (unitAppIso Y) (unitApp_over Y))

/-- The underlying unit over-map is the canonical reconstruction comparison. -/
theorem unitApp_hom_left (Y : CartesianOver X) :
    (unitApp Y).hom.hom.left = (unitAppIso Y).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unit comparisons are natural in cartesian simplicial over-maps. -/
theorem unitIso_naturality {Y Z : CartesianOver X} (f : Y ⟶ Z) :
    f ≫ (unitApp Z).hom = (unitApp Y).hom ≫ (toDatum ⋙ ofDatum).map f := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext n
  change f.hom.left.app n ≫ (IsCartesian.isPullback Z.property _).isoPullback.hom =
    (IsCartesian.isPullback Y.property _).isoPullback.hom ≫
      pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ f.hom.left.app (op ⦋0⦌)) _
  apply pullback.hom_ext
  · simpa only [Category.assoc, IsPullback.isoPullback_hom_fst,
      pullback.lift_fst, NatTrans.comp_app] using
      congrArg (fun α ↦ α.app n) f.hom.w
  · simpa only [Category.assoc, IsPullback.isoPullback_hom_snd,
      pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc] using
      (f.hom.left.naturality
        (SimplexCategory.const ⦋0⦌ n.unop (Fin.last n.unop.len)).op).symm

/-- The natural unit isomorphism of extraction followed by reconstruction. -/
def unitIso : 𝟭 (CartesianOver X) ≅ toDatum ⋙ ofDatum :=
  NatIso.ofComponents (fun Y ↦ unitApp Y) unitIso_naturality

/-- The degree-zero comparison admits the canonical inverse pullback lift. -/
theorem counitSchemeOverIso_lift_w (D : CartesianDatum X) :
    D.schemeOver.hom ≫ vertexMap ⦋0⦌ = (𝟙 D.schemeOver.left) ≫ D.schemeOver.hom := by
  simp [vertexMap_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero projection followed by its canonical lift is the identity. -/
theorem counitSchemeOverIso_hom_inv_id (D : CartesianDatum X) :
    pullback.snd (vertexMap ⦋0⦌) D.schemeOver.hom ≫
      pullback.lift D.schemeOver.hom (𝟙 _) (counitSchemeOverIso_lift_w D) =
      𝟙 (objAt D (op ⦋0⦌)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    simpa only [vertexMap_zero, Category.comp_id] using
      (pullback.condition (f := vertexMap (X := X) ⦋0⦌) (g := D.schemeOver.hom)).symm
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

/-- The canonical degree-zero lift followed by its projection is the identity. -/
theorem counitSchemeOverIso_inv_hom_id (D : CartesianDatum X) :
    pullback.lift D.schemeOver.hom (𝟙 _) (counitSchemeOverIso_lift_w D) ≫
      pullback.snd (vertexMap ⦋0⦌) D.schemeOver.hom = 𝟙 D.schemeOver.left := by
  exact pullback.lift_snd _ _ _

/-- The degree-zero projection lies over the identity of the degree-zero base. -/
theorem counitSchemeOverIso_over (D : CartesianDatum X) :
    pullback.snd (vertexMap ⦋0⦌) D.schemeOver.hom ≫ D.schemeOver.hom =
      (toDatumObj (ofDatumObjOver D)).schemeOver.hom := by
  change pullback.snd _ _ ≫ D.schemeOver.hom = pullback.fst _ _
  simpa only [vertexMap_zero, Category.comp_id] using
    (pullback.condition (f := vertexMap (X := X) ⦋0⦌) (g := D.schemeOver.hom)).symm

/-- The reconstructed degree-zero object is canonically isomorphic to the original over-object. -/
def counitSchemeOverIso (D : CartesianDatum X) :
    (toDatumObj (ofDatumObjOver D)).schemeOver ≅ D.schemeOver :=
  Over.isoMk
    { hom := pullback.snd (vertexMap ⦋0⦌) D.schemeOver.hom
      inv := pullback.lift D.schemeOver.hom (𝟙 _) (counitSchemeOverIso_lift_w D)
      hom_inv_id := counitSchemeOverIso_hom_inv_id D
      inv_hom_id := counitSchemeOverIso_inv_hom_id D }
    (counitSchemeOverIso_over D)

/-- The underlying counit over-map is the degree-zero pullback projection. -/
theorem counitSchemeOverIso_hom_left (D : CartesianDatum X) :
    (counitSchemeOverIso D).hom.left =
      pullback.snd (vertexMap ⦋0⦌) D.schemeOver.hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The counit projection commutes with the descent face isomorphisms. -/
theorem counitApp_hom_comm (D : CartesianDatum X) :
    (Over.pullback (X.δ (1 : Fin 2))).map (counitSchemeOverIso D).hom ≫ D.iso.hom =
      (toDatumObj (ofDatumObjOver D)).iso.hom ≫
        (Over.pullback (X.δ (0 : Fin 2))).map (counitSchemeOverIso D).hom := by
  let Y := ofDatumObjOver D
  have hfst (i : Fin 2) :
      (cartesianFaceIso Y.obj.hom Y.property i).inv.left ≫
        pullback.fst (Y.obj.hom.app (op ⦋0⦌)) (X.δ i) = (ofDatumObj D).δ i := by
    apply (cancel_epi (cartesianFaceIso Y.obj.hom Y.property i).hom.left).mp
    simp only [← Category.assoc, ← Over.comp_left, Iso.hom_inv_id,
      Over.id_left, Category.id_comp]
    exact (cartesianFaceIso_hom_left_comp_δ Y.obj.hom Y.property i).symm
  have hfst' (i : Fin 2) :
      (cartesianFaceIso Y.obj.hom Y.property i).inv.left ≫
        pullback.fst (toDatumObj (ofDatumObjOver D)).schemeOver.hom (X.δ i) =
        mapSimplex D (SimplexCategory.δ i) := hfst i
  have hedge : edgeMap (X := X) (SimplexCategory.δ (1 : Fin 2)) = 𝟙 (X _⦋1⦌) := by
    change X.map _ = _
    convert X.map_id (op ⦋1⦌) using 1
    congr 1
    apply Quiver.Hom.unop_inj
    ext i
    fin_cases i <;> rfl
  have hzero : mapSimplex D (SimplexCategory.δ (0 : Fin 2)) ≫
      pullback.snd (vertexMap ⦋0⦌) D.schemeOver.hom =
      pullback.snd (vertexMap ⦋1⦌) D.schemeOver.hom := by
    calc
      _ = mapSimplex D (𝟙 ⦋1⦌) ≫
          pullback.snd (vertexMap ⦋1⦌) D.schemeOver.hom := by
        simp only [mapSimplex, pullback.lift_snd]
        rfl
      _ = _ := by
        rw [show mapSimplex D (𝟙 ⦋1⦌) = 𝟙 (objAt D (op ⦋1⦌)) from
          mapSimplex_id D (op ⦋1⦌), Category.id_comp]
  have hone : (cartesianFaceIso Y.obj.hom Y.property 1).inv.left ≫
      ((Over.pullback (X.δ (1 : Fin 2))).map (counitSchemeOverIso D).hom).left =
      toFace D (SimplexCategory.δ (1 : Fin 2)) ≫ D.iso.inv.left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst,
        counitSchemeOverIso_hom_left]
      rw [← Category.assoc, hfst']
      exact pullback.lift_snd _ _ _
    · have hw := Over.w D.iso.inv
      change D.iso.inv.left ≫ pullback.snd _ _ = pullback.snd _ _ at hw
      simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd, hw,
        toFace, hedge, Category.comp_id, pullback.lift_snd]
      exact Over.w (cartesianFaceIso Y.obj.hom Y.property 1).inv
  change _ = ((cartesianFaceIso Y.obj.hom Y.property 1).hom ≫
    (cartesianFaceIso Y.obj.hom Y.property 0).inv) ≫ _
  apply (cancel_epi (cartesianFaceIso Y.obj.hom Y.property 1).inv).mp
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Category.assoc]
  rw [← Category.assoc, hone, Category.assoc, Over.inv_left_hom_left,
    Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc, toFace_fst, Over.pullback_map_left,
      pullback.lift_fst, counitSchemeOverIso_hom_left]
    rw [← Category.assoc, hfst']
    exact hzero.symm
  · simp only [Category.assoc, toFace, pullback.lift_snd, hedge, Category.comp_id,
      Over.pullback_map_left, pullback.lift_snd]
    exact (Over.w (cartesianFaceIso Y.obj.hom Y.property 0).inv).symm

/-- The inverse counit lift commutes with the descent face isomorphisms. -/
theorem counitApp_inv_comm (D : CartesianDatum X) :
    (Over.pullback (X.δ (1 : Fin 2))).map (counitSchemeOverIso D).inv ≫
        (toDatumObj (ofDatumObjOver D)).iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map (counitSchemeOverIso D).inv := by
  apply (cancel_mono ((Over.pullback (X.δ (0 : Fin 2))).map
    (counitSchemeOverIso D).hom)).mp
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Category.comp_id]
  rw [← counitApp_hom_comm, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp]

/-- The counit morphism followed by its inverse is the identity descent morphism. -/
theorem counitApp_hom_inv_id (D : CartesianDatum X) :
    homMk (counitSchemeOverIso D).hom (counitApp_hom_comm D) ≫
      homMk (counitSchemeOverIso D).inv (counitApp_inv_comm D) =
      𝟙 (toDatumObj (ofDatumObjOver D)) := by
  apply Subtype.ext
  change (counitSchemeOverIso D).hom ≫ (counitSchemeOverIso D).inv = 𝟙 _
  exact (counitSchemeOverIso D).hom_inv_id

/-- The inverse counit followed by the counit is the identity descent morphism. -/
theorem counitApp_inv_hom_id (D : CartesianDatum X) :
    homMk (counitSchemeOverIso D).inv (counitApp_inv_comm D) ≫
      homMk (counitSchemeOverIso D).hom (counitApp_hom_comm D) = 𝟙 D := by
  apply Subtype.ext
  change (counitSchemeOverIso D).inv ≫ (counitSchemeOverIso D).hom = 𝟙 _
  exact (counitSchemeOverIso D).inv_hom_id

/-- The counit isomorphism between reconstructed descent data and the original datum. -/
def counitApp (D : CartesianDatum X) : toDatum.obj (ofDatum.obj D) ≅ D where
  hom := homMk (counitSchemeOverIso D).hom (counitApp_hom_comm D)
  inv := homMk (counitSchemeOverIso D).inv (counitApp_inv_comm D)
  hom_inv_id := counitApp_hom_inv_id D
  inv_hom_id := counitApp_inv_hom_id D

/-- The underlying counit descent morphism is the canonical degree-zero over-map. -/
theorem counitApp_hom_left (D : CartesianDatum X) :
    (counitApp D).hom.left = (counitSchemeOverIso D).hom := rfl

/-- The counit comparisons are natural in descent morphisms. -/
theorem counitIso_naturality {D E : CartesianDatum X} (f : D ⟶ E) :
    (ofDatum ⋙ toDatum).map f ≫ (counitApp E).hom = (counitApp D).hom ≫ f := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change ofDatumMapApp f (op ⦋0⦌) ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ f.left.left
  exact pullback.lift_snd _ _ _

/-- The natural counit isomorphism of reconstruction followed by extraction. -/
def counitIso : ofDatum ⋙ toDatum ≅ 𝟭 (CartesianDatum X) :=
  NatIso.ofComponents (fun D ↦ counitApp D) counitIso_naturality

/-- Components of `unitIso` are `unitApp`. -/
theorem unitIso_app (Y : CartesianOver X) : unitIso.app Y = unitApp Y := rfl

/-- Components of `counitIso` are `counitApp`. -/
theorem counitIso_app (D : CartesianDatum X) : counitIso.app D = counitApp D := rfl

/-- The identity of cartesian pairs is the identity over `X _⦋0⦌`. -/
theorem Hom.id_left (D : CartesianDatum X) : (Hom.id D).left = 𝟙 D.schemeOver := rfl

/-- Composition of cartesian pairs is composition over `X _⦋0⦌`. -/
theorem Hom.comp_left {D E F : CartesianDatum X} (f : Hom D E) (g : Hom E F) :
    (Hom.comp f g).left = f.left ≫ g.left := rfl

/-- The structure morphism of `ofDatumObjOver D` is `ofDatumHom D`. -/
theorem ofDatumObjOver_hom (D : CartesianDatum X) :
    (ofDatumObjOver D).obj.hom = ofDatumHom D := rfl

end CartesianDatum

/-- Cartesian simplicial objects over a base are equivalent to its degree-zero descent data. -/
def cartesianOverEquivalence (X : SimplicialObject C) : CartesianOver X ≌ CartesianDatum X :=
  CategoryTheory.Equivalence.mk CartesianDatum.toDatum CartesianDatum.ofDatum
    CartesianDatum.unitIso CartesianDatum.counitIso

/-- The equivalence extracts the canonical degree-zero descent data. -/
theorem cartesianOverEquivalence_functor (X : SimplicialObject C) :
    (cartesianOverEquivalence X).functor = CartesianDatum.toDatum := rfl

/-- The inverse equivalence reconstructs last-vertex pullbacks and their simplex operators. -/
theorem cartesianOverEquivalence_inverse (X : SimplicialObject C) :
    (cartesianOverEquivalence X).inverse = CartesianDatum.ofDatum := rfl

/-- The equivalence extracts the original degree-zero object over the degree-zero base. -/
theorem cartesianOverEquivalence_functor_obj_schemeOver {X : SimplicialObject C}
    (Y : CartesianOver X) :
    ((cartesianOverEquivalence X).functor.obj Y).schemeOver =
      Over.mk (Y.obj.hom.app (op ⦋0⦌)) := rfl

end CategoryTheory.SimplicialObject
