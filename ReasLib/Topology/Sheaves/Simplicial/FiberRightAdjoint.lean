module
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.Sites.Coverage
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component

/-!
# Right extension from one degree of the diagram-open site

At `(i,U)` the right extension is the product over arrows `n ⟶ i` of
sections on the inverse image of `U`. Covers have fixed degree, so each
factor satisfies the ordinary open-cover sheaf condition.
-/
@[expose] public section
open CategoryTheory TopologicalSpace TopCat Opposite
noncomputable section
universe u
namespace CategoryTheory.SimplicialObject

/-- Inverse image of a diagram open along a fixed base arrow. -/
def fiberOpen (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (U : DiagramOpens X) (a : n ⟶ U.base) : Opens (X.obj n) :=
  (Opens.map (X.map a)).obj U.opens

/-- The canonical arrow from an inverse-image open to its diagram open. -/
def fiberOpenLift (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (U : DiagramOpens X) (a : n ⟶ U.base) :
    (DiagramOpens.fiber X n).obj (fiberOpen X n U a) ⟶ U :=
  DiagramOpens.homMk a (fun _ h => h)

/-- An arrow of diagram opens induces the corresponding containment of inverse images. -/
theorem fiberOpen_le (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    {U V : DiagramOpens X} (g : U ⟶ V) (a : n ⟶ U.base) :
    fiberOpen X n U a ≤ fiberOpen X n V (a ≫ g.base) := by
  intro x hx
  change (X.map (a ≫ g.base)).hom x ∈ V.opens
  rw [X.map_comp]
  exact g.mapsTo hx

/-- The product of sections indexed by arrows from a fixed degree. -/
def fiberRightSections (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    (U : (zariskiSite X)ᵒᵖ) : Type u :=
  (arrow : n ⟶ U.unop.base) → G.obj.obj (op (fiberOpen X n U.unop arrow))

/-- Restriction of indexed sections along a diagram-open arrow. -/
def fiberRightSectionsMap (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    {U V : (zariskiSite X)ᵒᵖ} (morphism : U ⟶ V) :
    fiberRightSections X n G U ⟶ fiberRightSections X n G V :=
  TypeCat.ofHom fun sections arrow =>
    G.obj.map (homOfLE (fiberOpen_le X n morphism.unop arrow)).op
      (sections (arrow ≫ morphism.unop.base))

/-- Restriction of indexed sections along an identity is the identity. -/
theorem fiberRightPresheaf_map_id (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    (U : (zariskiSite X)ᵒᵖ) :
    fiberRightSectionsMap X n G (𝟙 U) = 𝟙 (fiberRightSections X n G U) := by
  ext sections
  funext arrow
  change G.obj.map (homOfLE (fiberOpen_le X n (𝟙 U).unop arrow)).op
    (sections (arrow ≫ (𝟙 U).unop.base)) = sections arrow
  have h (a : n ⟶ U.unop.base) (ha : a = arrow)
      (i : fiberOpen X n U.unop arrow ⟶ fiberOpen X n U.unop a) :
      G.obj.map i.op (sections a) = sections arrow := by
    subst a
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    rw [hi, op_id, G.obj.map_id]
    rfl
  apply h
  change arrow ≫ 𝟙 _ = arrow
  exact Category.comp_id arrow

/-- Restriction of indexed sections respects composition. -/
theorem fiberRightPresheaf_map_comp (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    {U V W : (zariskiSite X)ᵒᵖ} (first : U ⟶ V) (second : V ⟶ W) :
    fiberRightSectionsMap X n G (first ≫ second) =
      fiberRightSectionsMap X n G first ≫ fiberRightSectionsMap X n G second := by
  ext sections
  funext arrow
  change G.obj.map (homOfLE (fiberOpen_le X n (first ≫ second).unop arrow)).op
      (sections (arrow ≫ (first ≫ second).unop.base)) =
    G.obj.map (homOfLE (fiberOpen_le X n second.unop arrow)).op
      (G.obj.map (homOfLE (fiberOpen_le X n first.unop (arrow ≫ second.unop.base))).op
        (sections ((arrow ≫ second.unop.base) ≫ first.unop.base)))
  simp only [unop_comp, show (second.unop ≫ first.unop).base =
    second.unop.base ≫ first.unop.base from rfl, Category.assoc]
  rw [← types_comp_apply, ← G.obj.map_comp]
  congr 1

/-- The product presheaf giving right extension from a degree. -/
def fiberRightPresheaf (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)) :
    (zariskiSite X)ᵒᵖ ⥤ Type u where
  obj := fiberRightSections X n G
  map := fiberRightSectionsMap X n G
  map_id := fiberRightPresheaf_map_id X n G
  map_comp := fiberRightPresheaf_map_comp X n G

/-- Restriction within one degree acts separately on each inverse-image factor. -/
theorem fiberRightPresheaf_map_homOfLE (X : SimplicialObject TopCat.{u})
    (n c : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    {U V : Opens (X.obj c)} (h : U ≤ V)
    (s : (fiberRightPresheaf X n G).obj (op ((DiagramOpens.fiber X c).obj V)))
    (a : n ⟶ c) :
    (fiberRightPresheaf X n G).map (DiagramOpens.homOfLE h).op s a =
      G.obj.map (homOfLE (show (Opens.map (X.map a)).obj U ≤
        (Opens.map (X.map a)).obj V from fun _ hx => h hx)).op (s a) := by
  change G.obj.map (homOfLE (fiberOpen_le X n (DiagramOpens.homOfLE h) a)).op
    (s (a ≫ 𝟙 c)) = _
  have he (b : n ⟶ c) (hb : b = a)
      (i : (Opens.map (X.map a)).obj U ⟶ (Opens.map (X.map b)).obj V) :
      G.obj.map i.op (s b) = G.obj.map (homOfLE
        (show (Opens.map (X.map a)).obj U ≤ (Opens.map (X.map a)).obj V
          from fun _ hx => h hx)).op (s a) := by
    subst b
    congr 2
  exact he _ (Category.comp_id a) _

/-- The product extension satisfies descent for an open cover in one degree. -/
theorem fiberRightPresheaf_isSheafFor (X : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    (U : DiagramOpens X) (ι : Type u) (V : ι → Opens (X.obj U.base))
    (h : ∀ i, V i ≤ U.opens) (hV : iSup V = U.opens) :
    Presieve.IsSheafFor (fiberRightPresheaf X n G)
      (Presieve.ofArrows (fun i => (DiagramOpens.fiber X U.base).obj (V i))
        (fun i => DiagramOpens.homOfLE (h i))) := by
  classical
  rw [Presieve.isSheafFor_arrows_iff]
  intro s hs
  have glue (a : n ⟶ U.base) :
      ∃! t : G.obj.obj (op (fiberOpen X n U a)),
        ∀ i, G.obj.map (homOfLE (show (Opens.map (X.map a)).obj (V i) ≤
          fiberOpen X n U a from fun _ hx => h i hx)).op t = s i a := by
    apply TopCat.Sheaf.existsUnique_gluing' (F := G)
      (fun i => (Opens.map (X.map a)).obj (V i)) (fiberOpen X n U a)
    · intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show (X.map a).hom x ∈ iSup V by
        rw [hV]; exact hx)
      exact Opens.mem_iSup.mpr ⟨i, hi⟩
    · intro i j
      have hij := congrFun (hs i j
        ((DiagramOpens.fiber X U.base).obj (V i ⊓ V j))
        (DiagramOpens.homOfLE inf_le_left) (DiagramOpens.homOfLE inf_le_right)
        (by
          apply DiagramOpens.Hom.ext
          change (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _)
          rfl)) a
      erw [fiberRightPresheaf_map_homOfLE, fiberRightPresheaf_map_homOfLE] at hij
      exact hij
  choose t ht hu using glue
  refine ⟨t, ?_, ?_⟩
  · intro i
    funext a
    erw [fiberRightPresheaf_map_homOfLE]
    exact ht a i
  · intro t' ht'
    funext a
    apply hu a
    intro i
    have hi := congrFun (ht' i) a
    erw [fiberRightPresheaf_map_homOfLE] at hi
    exact hi

/-- The product presheaf is a sheaf for the fixed-degree open-cover topology. -/
theorem fiberRightPresheaf_isSheaf (X : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)) :
    Presheaf.IsSheaf (zariskiTopology X) (fiberRightPresheaf X n G) := by
  let K : Coverage (DiagramOpens X) :=
    { toPrecoverage := DiagramOpens.precoverage X
      pullback := by
        intro U W f R hR
        obtain ⟨ι, V, h, hV, rfl⟩ := hR
        let V' : ι → Opens (X.obj W.base) := fun i =>
          (Opens.map (X.map f.base)).obj (V i) ⊓ W.opens
        let h' : ∀ i, V' i ≤ W.opens := fun _ => inf_le_right
        refine ⟨Presieve.ofArrows (fun i => (DiagramOpens.fiber X W.base).obj (V' i))
          (fun i => DiagramOpens.homOfLE (h' i)), ?_, ?_⟩
        · refine ⟨ι, V', h', ?_, rfl⟩
          apply le_antisymm (iSup_le h')
          intro x hx
          obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
            (show (X.map f.base).hom x ∈ iSup V by rw [hV]; exact f.mapsTo hx)
          exact Opens.mem_iSup.mpr ⟨i, hi, hx⟩
        · intro Z g hg
          obtain ⟨i⟩ := hg
          refine ⟨(DiagramOpens.fiber X U.base).obj (V i),
            DiagramOpens.homMk f.base (fun _ hx => hx.1),
            DiagramOpens.homOfLE (h i), ⟨i⟩, ?_⟩
          apply DiagramOpens.Hom.ext
          change f.base ≫ 𝟙 _ = 𝟙 _ ≫ f.base
          simp }
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf K.toPrecoverage.toGrothendieck _
  rw [Coverage.toGrothendieck_toPrecoverage, Presieve.isSheaf_coverage]
  intro U R hR
  obtain ⟨ι, V, h, hV, rfl⟩ := hR
  exact fiberRightPresheaf_isSheafFor X n G U ι V h hV

/-- A sheaf morphism acts on each indexed section. -/
def fiberRightMapApp (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    {G H : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)} (morphism : G ⟶ H)
    (U : (zariskiSite X)ᵒᵖ) :
    (fiberRightPresheaf X n G).obj U ⟶ (fiberRightPresheaf X n H).obj U :=
  TypeCat.ofHom fun sections arrow => morphism.hom.app _ (sections arrow)

/-- The action of a sheaf morphism on indexed sections is natural in diagram opens. -/
theorem fiberRight_map_naturality (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    {G H : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)} (morphism : G ⟶ H)
    {U V : (zariskiSite X)ᵒᵖ} (restriction : U ⟶ V) :
    (fiberRightPresheaf X n G).map restriction ≫ fiberRightMapApp X n morphism V =
      fiberRightMapApp X n morphism U ≫ (fiberRightPresheaf X n H).map restriction := by
  ext sections
  funext arrow
  exact ConcreteCategory.congr_hom (morphism.hom.naturality
    (homOfLE (fiberOpen_le X n restriction.unop arrow)).op)
    (sections (arrow ≫ restriction.unop.base))

/-- The induced morphism of product-extension sheaves. -/
def fiberRightMap (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    {G H : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)} (morphism : G ⟶ H) :
    (⟨fiberRightPresheaf X n G, fiberRightPresheaf_isSheaf X n G⟩ :
      Sheaf (zariskiTopology X) (Type u)) ⟶
    ⟨fiberRightPresheaf X n H, fiberRightPresheaf_isSheaf X n H⟩ :=
  ⟨{ app := fiberRightMapApp X n morphism
     naturality := fun _ _ restriction => fiberRight_map_naturality X n morphism restriction }⟩

/-- Product right extension sends identity sheaf morphisms to identities. -/
theorem fiberRight_map_id (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)) :
    fiberRightMap X n (𝟙 G) = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  rfl

/-- Product right extension preserves composition of sheaf morphisms. -/
theorem fiberRight_map_comp (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    {G H K : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)}
    (first : G ⟶ H) (second : H ⟶ K) :
    fiberRightMap X n (first ≫ second) =
      fiberRightMap X n first ≫ fiberRightMap X n second := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  rfl

/-- Right extension applies a sheaf morphism to each indexed section. -/
def fiberRight (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u) ⥤ Sheaf (zariskiTopology X) (Type u) where
  obj G := ⟨fiberRightPresheaf X n G, fiberRightPresheaf_isSheaf X n G⟩
  map := fiberRightMap X n
  map_id := fiberRight_map_id X n
  map_comp := fiberRight_map_comp X n

/-- The identity-stage inverse-image open agrees with the original open. -/
theorem fiberOpen_id (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (U : Opens (X.obj n)) :
    fiberOpen X n ((DiagramOpens.fiber X n).obj U) (𝟙 n) = U := by
  change (Opens.map (X.map (𝟙 n))).obj U = U
  rw [X.map_id, Opens.map_id_obj]

variable (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)

/-- Restriction of a section along each inverse-image diagram arrow. -/
def fiberRightUnitAppMap (F : Sheaf (zariskiTopology X) (Type u))
    (U : (zariskiSite X)ᵒᵖ) :
    F.obj.obj U ⟶ ((sheafFiber X n (Type u) ⋙ fiberRight X n).obj F).obj.obj U :=
  TypeCat.ofHom fun sections arrow => F.obj.map (fiberOpenLift X n U.unop arrow).op sections

/-- Restriction along inverse-image arrows is natural in diagram opens. -/
theorem fiberRightUnit_app_naturality (F : Sheaf (zariskiTopology X) (Type u))
    {U V : (zariskiSite X)ᵒᵖ} (morphism : U ⟶ V) :
    F.obj.map morphism ≫ fiberRightUnitAppMap X n F V =
      fiberRightUnitAppMap X n F U ≫
        ((sheafFiber X n (Type u) ⋙ fiberRight X n).obj F).obj.map morphism := by
  ext sections
  funext arrow
  change F.obj.map (fiberOpenLift X n V.unop arrow).op
      (F.obj.map morphism sections) =
    F.obj.map ((DiagramOpens.fiber X n).map
      (homOfLE (fiberOpen_le X n morphism.unop arrow))).op
      (F.obj.map (fiberOpenLift X n U.unop (arrow ≫ morphism.unop.base)).op sections)
  rw [← types_comp_apply, ← F.obj.map_comp, ← types_comp_apply, ← F.obj.map_comp]
  congr 2

/-- The sheaf map restricting sections to all inverse-image factors. -/
def fiberRightUnitApp (F : Sheaf (zariskiTopology X) (Type u)) :
    F ⟶ (sheafFiber X n (Type u) ⋙ fiberRight X n).obj F :=
  ⟨{ app := fiberRightUnitAppMap X n F
     naturality := fun _ _ morphism => fiberRightUnit_app_naturality X n F morphism }⟩

/-- Restriction to all inverse-image factors is natural in sheaves. -/
theorem fiberRightUnit_naturality {F G : Sheaf (zariskiTopology X) (Type u)}
    (morphism : F ⟶ G) :
    morphism ≫ fiberRightUnitApp X n G =
      fiberRightUnitApp X n F ≫ (sheafFiber X n (Type u) ⋙ fiberRight X n).map morphism := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext sections
  funext arrow
  exact ConcreteCategory.congr_hom (morphism.hom.naturality
    (fiberOpenLift X n U.unop arrow).op).symm sections

/-- The unit restricts a section along each inverse-image diagram arrow. -/
def fiberRightUnit : 𝟭 _ ⟶ sheafFiber X n (Type u) ⋙ fiberRight X n where
  app := fiberRightUnitApp X n
  naturality := fun _ _ morphism => fiberRightUnit_naturality X n morphism

/-- Evaluation at the identity-arrow factor, transported to the original open. -/
def fiberRightCounitAppMap
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    (U : (Opens (X.obj n))ᵒᵖ) :
    ((fiberRight X n ⋙ sheafFiber X n (Type u)).obj G).obj.obj U ⟶ G.obj.obj U :=
  TypeCat.ofHom fun sections =>
    G.obj.map (eqToHom (fiberOpen_id X n U.unop).symm).op (sections (𝟙 n))

/-- Evaluation of the identity-arrow factor is natural in opens. -/
theorem fiberRightCounit_app_naturality
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    {U V : (Opens (X.obj n))ᵒᵖ} (morphism : U ⟶ V) :
    ((fiberRight X n ⋙ sheafFiber X n (Type u)).obj G).obj.map morphism ≫
        fiberRightCounitAppMap X n G V =
      fiberRightCounitAppMap X n G U ≫ G.obj.map morphism := by
  ext sections
  change G.obj.map (eqToHom (fiberOpen_id X n V.unop).symm).op
      (G.obj.map (homOfLE (fiberOpen_le X n
        ((DiagramOpens.fiber X n).map morphism.unop) (𝟙 n))).op
        (sections (𝟙 n ≫ ((DiagramOpens.fiber X n).map morphism.unop).base))) =
    G.obj.map morphism
      (G.obj.map (eqToHom (fiberOpen_id X n U.unop).symm).op (sections (𝟙 n)))
  simp only [DiagramOpens.fiber_map_base, Category.comp_id]
  rw [← types_comp_apply, ← G.obj.map_comp, ← types_comp_apply, ← G.obj.map_comp]
  congr 1

/-- The sheaf map evaluating the identity-arrow factor. -/
def fiberRightCounitApp
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)) :
    (fiberRight X n ⋙ sheafFiber X n (Type u)).obj G ⟶ G :=
  ⟨{ app := fiberRightCounitAppMap X n G
     naturality := fun _ _ morphism => fiberRightCounit_app_naturality X n G morphism }⟩

/-- Evaluation of the identity-arrow factor is natural in sheaves. -/
theorem fiberRightCounit_naturality
    {G H : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)} (morphism : G ⟶ H) :
    (fiberRight X n ⋙ sheafFiber X n (Type u)).map morphism ≫ fiberRightCounitApp X n H =
      fiberRightCounitApp X n G ≫ morphism := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext sections
  exact ConcreteCategory.congr_hom (morphism.hom.naturality
    (eqToHom (fiberOpen_id X n U.unop).symm).op).symm (sections (𝟙 n))

/-- The counit evaluates the identity-arrow factor at the original open. -/
def fiberRightCounit : fiberRight X n ⋙ sheafFiber X n (Type u) ⟶ 𝟭 _ where
  app := fiberRightCounitApp X n
  naturality := fun _ _ morphism => fiberRightCounit_naturality X n morphism

/-- The unit and counit satisfy the triangle identity on product right extensions. -/
theorem sheafFiberRightAdjunction_right_triangle
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u)) :
    (fiberRightUnit X n).app ((fiberRight X n).obj G) ≫
      (fiberRight X n).map ((fiberRightCounit X n).app G) = 𝟙 ((fiberRight X n).obj G) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext sections
  funext arrow
  change G.obj.map (eqToHom (fiberOpen_id X n (fiberOpen X n U.unop arrow)).symm).op
      (G.obj.map (homOfLE (fiberOpen_le X n
        (fiberOpenLift X n U.unop arrow) (𝟙 n))).op
        (sections (𝟙 n ≫ arrow))) = sections arrow
  rw [← types_comp_apply, ← G.obj.map_comp]
  have h (a : n ⟶ U.unop.base) (ha : a = arrow)
      (i : op (fiberOpen X n U.unop a) ⟶ op (fiberOpen X n U.unop arrow)) :
      G.obj.map i (sections a) = sections arrow := by
    subst a
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    rw [hi, G.obj.map_id]
    rfl
  exact h _ (Category.id_comp arrow) _

/-- Degree restriction `sheafFiber` is left adjoint to the explicit product right extension. -/
def sheafFiberRightAdjunction : sheafFiber X n (Type u) ⊣ fiberRight X n where
  unit := fiberRightUnit X n
  counit := fiberRightCounit X n
  left_triangle_components F := by
    ext U s
    change F.obj.map ((DiagramOpens.fiber X n).map
        (eqToHom (fiberOpen_id X n U.unop).symm)).op
      (F.obj.map (fiberOpenLift X n ((DiagramOpens.fiber X n).obj U.unop) (𝟙 n)).op s) = s
    rw [← types_comp_apply, ← F.obj.map_comp, ← op_comp]
    have h : (DiagramOpens.fiber X n).map (eqToHom (fiberOpen_id X n U.unop).symm) ≫
        fiberOpenLift X n ((DiagramOpens.fiber X n).obj U.unop) (𝟙 n) =
        𝟙 ((DiagramOpens.fiber X n).obj U.unop) := by
      apply DiagramOpens.Hom.ext
      change 𝟙 n ≫ 𝟙 n = 𝟙 n
      simp
    rw [h, op_id, F.obj.map_id]
    rfl
  right_triangle_components := sheafFiberRightAdjunction_right_triangle X n

end CategoryTheory.SimplicialObject
