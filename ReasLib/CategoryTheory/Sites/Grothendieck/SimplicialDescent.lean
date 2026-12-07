module

public import ReasLib.CategoryTheory.Sites.Grothendieck.Cartesian
public import ReasLib.CategoryTheory.Sites.Simplicial.FaceDescent
public import ReasLib.CategoryTheory.Sites.Topos.Composition

/-!
# Coface descent for sheaves on a fiberwise simplicial site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open CategoryTheory.SimplicialSites.Sheaf (vertexOp edgeOp)

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck.Sheaf

variable (C : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsFiberwiseSite C J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology C J) (Type w)]
variable (A : Type (w + 1)) [Category.{w} A]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck A]
variable [HasWeakSheafify (topology C J) A]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj (op n))ᵒᵖ ⥤ A),
    (C.map φ.op).toFunctor.op.HasPointwiseRightKanExtension P]

/-- The sheafified inverse image is left adjoint to cocontinuous sheaf pushforward. -/
def inverseImageAdjunction {m n : SimplexCategory} (φ : m ⟶ n) :
    sheafInverseImage C J A φ ⊣
      (C.map φ.op).toFunctor.sheafPushforwardCocontinuous A
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck :=
  (((C.map φ.op).toFunctor.op.ranAdjunction A).comp
    (sheafificationAdjunction (J (op n)).toGrothendieck A)).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf (J (op m)).toGrothendieck A)
      (Functor.FullyFaithful.id _) (Iso.refl _)
      ((C.map φ.op).toFunctor.sheafPushforwardCocontinuousCompSheafToPresheafIso A
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck).symm

/-- Inverse image along a composite simplex operator identifies with successive inverse images. -/
def inverseImageCompIso {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    sheafInverseImage C J A (ψ ≫ φ) ≅
      sheafInverseImage C J A ψ ⋙ sheafInverseImage C J A φ :=
  (Adjunction.leftAdjointUniq
    (((inverseImageAdjunction C J A ψ).comp (inverseImageAdjunction C J A φ)).ofNatIsoRight
      (Functor.sheafPushforwardCocontinuousComp'
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck (J (op l)).toGrothendieck
        (C.map φ.op).toFunctor (C.map ψ.op).toFunctor (map_comp_toFunctor C ψ φ)))
    (inverseImageAdjunction C J A (ψ ≫ φ))).symm

/-- Equal simplex operators induce the same sheaf inverse image. -/
def recodeInverseImage {m n : SimplexCategory} {φ ψ : m ⟶ n} (h : φ = ψ) :
    sheafInverseImage C J A φ ≅ sheafInverseImage C J A ψ :=
  eqToIso (congrArg (fun t : m ⟶ n ↦ sheafInverseImage C J A t) h)

/-- Inverse image along an identity simplex operator identifies with the identity functor. -/
def inverseImageIdIso (n : SimplexCategory) :
    sheafInverseImage C J A (𝟙 n) ≅ 𝟭 (Sheaf (J (op n)).toGrothendieck A) :=
  let e :
      (Functor.whiskeringLeft (C.obj (op n))ᵒᵖ (C.obj (op n))ᵒᵖ A).obj
        (C.map (𝟙 n).op).toFunctor.op ≅ 𝟭 ((C.obj (op n))ᵒᵖ ⥤ A) :=
    (Functor.whiskeringLeft _ _ A).mapIso
        (NatIso.op (Cat.Hom.toNatIso (eqToIso (C.map_id (op n))))).symm ≪≫
      Functor.whiskeringLeftObjIdIso
  Functor.isoWhiskerLeft (sheafToPresheaf (J (op n)).toGrothendieck A)
      (Functor.isoWhiskerRight e (presheafToSheaf (J (op n)).toGrothendieck A) ≪≫
        Functor.leftUnitor _) ≪≫
    (sheafificationNatIso (J (op n)).toGrothendieck A).symm

/-- The pullback of `α` along a 2-face `δ i`, as a morphism of sheaves on `C_2`. -/
def facePullback (i : Fin 3) {F : Sheaf ((J (op ⦋0⦌)).toGrothendieck) A}
    (α : (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).obj F ≅
      (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).obj F) :
    (sheafInverseImage C J A
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ i)).obj F ⟶
      (sheafInverseImage C J A
        (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ i)).obj F :=
  (inverseImageCompIso C J A (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.δ i)).hom.app
      F ≫
    (sheafInverseImage C J A (SimplexCategory.δ i)).map α.hom ≫
    (inverseImageCompIso C J A (SimplexCategory.δ (0 : Fin 2))
        (SimplexCategory.δ i)).inv.app F

/-- `(f_{δ 1})⁻¹ α` transported to a morphism out of `(f_{δ 1 ≫ δ 2})⁻¹ F`. -/
def cocycleLeft {F : Sheaf ((J (op ⦋0⦌)).toGrothendieck) A}
    (α : (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).obj F ≅
      (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).obj F) :
    (sheafInverseImage C J A
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))).obj F ⟶
      (sheafInverseImage C J A
        (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))).obj F :=
  (recodeInverseImage C J A
        (SimplexCategory.δ_comp_δ_self (i := (1 : Fin 2))).symm).hom.app F ≫
    facePullback C J A 1 α

/-- `(f_{δ 0})⁻¹ α ∘ (f_{δ 2})⁻¹ α` after the `δ_comp_δ` identifications on `C_2`. -/
def cocycleRight {F : Sheaf ((J (op ⦋0⦌)).toGrothendieck) A}
    (α : (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).obj F ≅
      (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).obj F) :
    (sheafInverseImage C J A
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))).obj F ⟶
      (sheafInverseImage C J A
        (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))).obj F :=
  facePullback C J A 2 α ≫
    (recodeInverseImage C J A
        (SimplexCategory.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2))
          (Fin.zero_le _))).hom.app F ≫
    facePullback C J A 0 α ≫
    (recodeInverseImage C J A
        (SimplexCategory.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2))
          le_rfl).symm).hom.app F

/-- A pair `(F, α)` with `F` a sheaf on `C_0` and `α : (f_{δ 1})⁻¹ F ≅ (f_{δ 0})⁻¹ F` on
`C_1` satisfying the `C_2` cocycle `(f_{δ 1})⁻¹ α = (f_{δ 0})⁻¹ α ∘ (f_{δ 2})⁻¹ α`. -/
structure FaceDescent.Obj where
  /-- The sheaf `F` on `C_0`. -/
  sheaf : Sheaf ((J (op ⦋0⦌)).toGrothendieck) A
  /-- The isomorphism `α : (f_{δ 1})⁻¹ F ≅ (f_{δ 0})⁻¹ F` of sheaves on `C_1`. -/
  iso :
    (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).obj sheaf ≅
      (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).obj sheaf
  /-- The cocycle `(f_{δ 1})⁻¹ α = (f_{δ 0})⁻¹ α ∘ (f_{δ 2})⁻¹ α` on `C_2`. -/
  cocycle : cocycleLeft C J A iso = cocycleRight C J A iso

namespace FaceDescent

variable {C J A}

/-- Build face-descent data from a sheaf on `C_0`, a coface isomorphism on `C_1`, and the
cocycle proof. -/
def ofIso (F : Sheaf ((J (op ⦋0⦌)).toGrothendieck) A)
    (α : (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).obj F ≅
      (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).obj F)
    (hcocycle : cocycleLeft C J A α = cocycleRight C J A α) :
    Obj C J A where
  sheaf := F
  iso := α
  cocycle := hcocycle

/-- The coface comparison is invertible and satisfies the degree-two cocycle. -/
theorem spec (D : Obj C J A) :
    IsIso D.iso.hom ∧ cocycleLeft C J A D.iso = cocycleRight C J A D.iso :=
  ⟨inferInstance, D.cocycle⟩

/-- A morphism of face-descent pairs is a map of the underlying sheaves on `C_0` commuting
with `α`. -/
structure Hom (D E : Obj C J A) where
  /-- The underlying morphism of sheaves on `C_0`. -/
  hom : D.sheaf ⟶ E.sheaf
  /-- Commutation with the coface isomorphisms on `C_1`. -/
  comm :
    (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).map hom ≫ E.iso.hom =
      D.iso.hom ≫ (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).map hom

omit [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
  [HasWeakSheafify (topology C J) (Type w)] [HasWeakSheafify (topology C J) A] in
/-- Morphisms of face-descent pairs are determined by their underlying sheaf maps. -/
@[ext]
theorem Hom.ext {D E : Obj C J A} {f g : Hom D E} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Build a morphism of face-descent pairs from a sheaf map commuting with `α`. -/
def homMk {D E : Obj C J A} (f : D.sheaf ⟶ E.sheaf)
    (comm :
      (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).map f ≫ E.iso.hom =
        D.iso.hom ≫ (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).map f) :
    Hom D E where
  hom := f
  comm := comm

/-- The morphism constructor has the prescribed underlying map and commutes with
both coface inverse images. -/
theorem homMk_spec {D E : Obj C J A} (f : D.sheaf ⟶ E.sheaf)
    (comm :
      (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).map f ≫ E.iso.hom =
      D.iso.hom ≫ (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).map f) :
    (homMk f comm).hom = f ∧
      (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).map (homMk f comm).hom ≫ E.iso.hom =
      D.iso.hom ≫ (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).map (homMk f comm).hom :=
  ⟨rfl, comm⟩

/-- The identity morphism of face-descent pairs. -/
def Hom.id (D : Obj C J A) : Hom D D :=
  homMk (𝟙 D.sheaf) (by simp)

/-- Composition of morphisms of face-descent pairs. -/
def Hom.comp {D E F : Obj C J A} (f : Hom D E) (g : Hom E F) : Hom D F :=
  homMk (f.hom ≫ g.hom) (by
    simp only [Functor.map_comp, Category.assoc]
    rw [g.comm]
    rw [← Category.assoc, f.comm, Category.assoc])

/-- The explicit category structure on coface descent objects. -/
@[reducible]
def categoryData : Category (Obj C J A) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by intros X Y f; cases f; simp [Hom.id, Hom.comp, homMk]
  comp_id := by intros X Y f; cases f; simp [Hom.id, Hom.comp, homMk]
  assoc := by intros W X Y Z f g h; cases f; cases g; cases h; simp [Hom.comp, homMk]

end FaceDescent

/-- The bundled category of degree-zero sheaves with an invertible coface comparison
satisfying the degree-two cocycle. -/
def FaceDescent : Cat :=
  ⟨FaceDescent.Obj C J A, FaceDescent.categoryData⟩

namespace FaceDescent

variable {C J A}

/-- The reconstructed comparison `G(φ) : (f_φ)⁻¹ G_n ⟶ G_m` attached to a pair `(F, α)`. -/
def transitionOf {n m : SimplexCategory} (φ : n ⟶ m) (D : FaceDescent C J A) :
    (sheafInverseImage C J A φ).obj
        ((sheafInverseImage C J A (vertexOp n)).obj D.sheaf) ⟶
      (sheafInverseImage C J A (vertexOp m)).obj D.sheaf :=
  (inverseImageCompIso C J A (vertexOp n) φ).inv.app D.sheaf ≫
    (recodeInverseImage C J A
        (SimplexCategory.Hom.ext_zero_left (vertexOp n ≫ φ)
          (SimplexCategory.δ (1 : Fin 2) ≫ edgeOp φ))).hom.app D.sheaf ≫
    (inverseImageCompIso C J A (SimplexCategory.δ (1 : Fin 2)) (edgeOp φ)).hom.app
      D.sheaf ≫
    (sheafInverseImage C J A (edgeOp φ)).map D.iso.hom ≫
    (inverseImageCompIso C J A (SimplexCategory.δ (0 : Fin 2)) (edgeOp φ)).inv.app
      D.sheaf ≫
    (recodeInverseImage C J A
        (SimplexCategory.Hom.ext_zero_left
          (SimplexCategory.δ (0 : Fin 2) ≫ edgeOp φ) (vertexOp m))).hom.app D.sheaf

end FaceDescent

omit [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
  [HasWeakSheafify (topology C J) (Type w)] [HasWeakSheafify (topology C J) A] in
/-- The reconstructed transition is natural in morphisms of face-descent pairs. -/
theorem FaceDescent.transitionOf_naturality {n m : SimplexCategory} (φ : n ⟶ m)
    {D E : FaceDescent C J A} (α : FaceDescent.Hom D E) :
    (sheafInverseImage C J A φ).map
        ((sheafInverseImage C J A (vertexOp n)).map α.hom) ≫
        FaceDescent.transitionOf φ E =
      FaceDescent.transitionOf φ D ≫
        (sheafInverseImage C J A (vertexOp m)).map α.hom := by
  simp only [FaceDescent.transitionOf, Category.assoc]
  erw [(inverseImageCompIso C J A (vertexOp n) φ).inv.naturality_assoc α.hom]
  erw [(recodeInverseImage C J A
    (SimplexCategory.Hom.ext_zero_left (vertexOp n ≫ φ)
      (SimplexCategory.δ (1 : Fin 2) ≫ edgeOp φ))).hom.naturality_assoc α.hom]
  erw [(inverseImageCompIso C J A (SimplexCategory.δ (1 : Fin 2))
    (edgeOp φ)).hom.naturality_assoc α.hom]
  simp only [Functor.comp_map]
  erw [← Functor.map_comp_assoc, α.comm, Functor.map_comp_assoc]
  erw [(inverseImageCompIso C J A (SimplexCategory.δ (0 : Fin 2))
    (edgeOp φ)).inv.naturality_assoc α.hom]
  erw [(recodeInverseImage C J A
    (SimplexCategory.Hom.ext_zero_left
      (SimplexCategory.δ (0 : Fin 2) ≫ edgeOp φ) (vertexOp m))).hom.naturality α.hom]
  rfl

attribute [instance] cartesian_isCartesian

/-- Extract the pair `(F_0, α)` from a cartesian sheaf, with
`α = F(δ 1) ≪≫ F(δ 0).symm`. -/
def toDescent (F : Cartesian C J A) : FaceDescent C J A :=
  FaceDescent.ofIso ((fiberRestrict C J A ⦋0⦌).obj F.obj)
    (transitionIso C J A F.obj (SimplexCategory.δ (1 : Fin 2)) ≪≫
      (transitionIso C J A F.obj (SimplexCategory.δ (0 : Fin 2))).symm)
    sorry

/-- The sheaf on `C_0` extracted by `toDescent` is the degree-zero component. -/
theorem toDescent_sheaf (F : Cartesian C J A) :
    (toDescent C J A F).sheaf = (fiberRestrict C J A ⦋0⦌).obj F.obj :=
  rfl

/-- Restriction along a total-category arrow uses its fiber map, the sheafification
unit, and the last-vertex transition. -/
def ofDescentPresheafMap (D : FaceDescent C J A) {U V : Grothendieck C} (η : U ⟶ V) :
    ((sheafInverseImage C J A (vertexOp V.base.unop)).obj D.sheaf).obj.obj (op V.fiber) ⟶
      ((sheafInverseImage C J A (vertexOp U.base.unop)).obj D.sheaf).obj.obj (op U.fiber) :=
  let Gm := (sheafInverseImage C J A (vertexOp V.base.unop)).obj D.sheaf
  let P := (C.map η.base).toFunctor.op ⋙ Gm.obj
  Gm.obj.map η.fiber.op ≫
    ((sheafificationAdjunction (J U.base).toGrothendieck A).unit.app P).app (op U.fiber) ≫
    (FaceDescent.transitionOf η.base.unop D).hom.app (op U.fiber)

/-- The assembled presheaf on `C_total` associated to a pair `(F, α)`: value at `U` is
`(f_{τ^{deg U}_{deg U}})⁻¹ F` at `U.fiber`. -/
def ofDescentPresheaf (D : FaceDescent C J A) : (Grothendieck C)ᵒᵖ ⥤ A where
  obj W :=
    ((sheafInverseImage C J A (vertexOp (W.unop.base.unop))).obj D.sheaf).obj.obj
      (op (W.unop.fiber))
  map {W Z} η := ofDescentPresheafMap C J A D η.unop
  map_id := sorry
  map_comp := sorry

/-- Assemble a sheaf on `C_total` from a face-descent pair. -/
def ofDescent (D : FaceDescent C J A) : Sheaf (topology C J) A :=
  ⟨ofDescentPresheaf C J A D, sorry⟩

/-- Sections of `ofDescent D` over `U` are the sections of `(f_{τ^{deg U}_{deg U}})⁻¹ F`
over `U.fiber`. -/
theorem ofDescent_obj_app (D : FaceDescent C J A) (U : Grothendieck C) :
    (ofDescent C J A D).obj.obj (op U) =
      ((sheafInverseImage C J A (vertexOp (U.base.unop))).obj D.sheaf).obj.obj (op (U.fiber)) :=
  rfl

/-- The sheaf morphism on `C_total` induced by a morphism of face-descent pairs. -/
def ofDescentMap {D E : FaceDescent C J A} (α : FaceDescent.Hom D E) :
    ofDescent C J A D ⟶ ofDescent C J A E :=
  ObjectProperty.homMk
    { app := fun W ↦
        ((sheafInverseImage C J A (vertexOp (W.unop.base.unop))).map α.hom).hom.app
          (op (W.unop.fiber))
      naturality := by
        intro W Z η
        let a := ((sheafInverseImage C J A (vertexOp W.unop.base.unop)).map α.hom).hom
        let k := Functor.whiskerLeft (C.map η.unop.base).toFunctor.op a
        have ht := congrArg (fun f ↦ f.hom.app (op Z.unop.fiber))
          (FaceDescent.transitionOf_naturality C J A η.unop.base.unop α)
        have hu := congrArg (fun f ↦ f.app (op Z.unop.fiber))
          ((sheafificationAdjunction (J Z.unop.base).toGrothendieck A).unit.naturality k)
        change k.app (op Z.unop.fiber) ≫
            ((sheafificationAdjunction (J Z.unop.base).toGrothendieck A).unit.app
              ((C.map η.unop.base).toFunctor.op ⋙
                ((sheafInverseImage C J A (vertexOp W.unop.base.unop)).obj E.sheaf).obj)).app
                  (op Z.unop.fiber) =
          ((sheafificationAdjunction (J Z.unop.base).toGrothendieck A).unit.app
            ((C.map η.unop.base).toFunctor.op ⋙
              ((sheafInverseImage C J A (vertexOp W.unop.base.unop)).obj D.sheaf).obj)).app
                (op Z.unop.fiber) ≫
            ((presheafToSheaf (J Z.unop.base).toGrothendieck A).map k).hom.app
              (op Z.unop.fiber) at hu
        have hu' := congrArg
          (fun f ↦ f ≫ (FaceDescent.transitionOf η.unop.base.unop E).hom.app (op Z.unop.fiber)) hu
        simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at ht hu'
        change ofDescentPresheafMap C J A D η.unop ≫
            ((sheafInverseImage C J A (vertexOp Z.unop.base.unop)).map α.hom).hom.app
              (op Z.unop.fiber) =
          a.app (op W.unop.fiber) ≫ ofDescentPresheafMap C J A E η.unop
        simp only [ofDescentPresheafMap, Category.assoc]
        have hu'' := (Category.assoc _ _ _).symm.trans (hu'.trans (Category.assoc _ _ _))
        erw [← ht, ← hu'']
        erw [← Category.assoc, a.naturality η.unop.fiber.op, Category.assoc]
        rfl }

omit [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
  [HasWeakSheafify (topology C J) (Type w)] [HasWeakSheafify (topology C J) A]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj (op n))ᵒᵖ ⥤ A),
    (C.map φ.op).toFunctor.op.HasPointwiseRightKanExtension P] in
/-- Naturality of sheafified transitions follows from the sheafification adjunction. -/
theorem sheafTransition_naturality_via_adjunction {m n : SimplexCategory} (φ : m ⟶ n)
    {G H : Sheaf (topology C J) A} (f : G ⟶ H) :
    (fiberRestrict C J A m ⋙ sheafInverseImage C J A φ).map f ≫
        sheafTransition C J A φ H =
      sheafTransition C J A φ G ≫ (fiberRestrict C J A n).map f := by
  change (presheafToSheaf (J (op n)).toGrothendieck A).map
      (Functor.whiskerLeft (C.map φ.op).toFunctor.op ((fiberRestrict C J A m).map f).hom) ≫
        _ = _
  apply (sheafificationAdjunction (J (op n)).toGrothendieck A).homEquiv_naturality_right_square
  ext X
  exact (f.hom.naturality ((NatTrans.op (ιNatTrans φ.op)).app X)).symm

/-- The functor sending a cartesian sheaf to the extracted pair `(F_0, α)`. -/
def toDescentFunctor : Cartesian C J A ⥤ FaceDescent C J A where
  obj F := toDescent C J A F
  map {F G} f := FaceDescent.homMk ((fiberRestrict C J A ⦋0⦌).map f.hom) (by
    let t₁F := transitionIso C J A F.obj (SimplexCategory.δ (1 : Fin 2))
    let t₁G := transitionIso C J A G.obj (SimplexCategory.δ (1 : Fin 2))
    let t₀F := transitionIso C J A F.obj (SimplexCategory.δ (0 : Fin 2))
    let t₀G := transitionIso C J A G.obj (SimplexCategory.δ (0 : Fin 2))
    let f₀ := (fiberRestrict C J A ⦋0⦌).map f.hom
    let f₁ := (fiberRestrict C J A ⦋0 + 1⦌).map f.hom
    let p₁ := (sheafInverseImage C J A (SimplexCategory.δ (1 : Fin 2))).map f₀
    let p₀ := (sheafInverseImage C J A (SimplexCategory.δ (0 : Fin 2))).map f₀
    have h₁ : p₁ ≫ t₁G.hom = t₁F.hom ≫ f₁ :=
      sheafTransition_naturality_via_adjunction C J A (SimplexCategory.δ (1 : Fin 2)) f.hom
    have h₀ : p₀ ≫ t₀G.hom = t₀F.hom ≫ f₁ :=
      sheafTransition_naturality_via_adjunction C J A (SimplexCategory.δ (0 : Fin 2)) f.hom
    have h₀' : f₁ ≫ t₀G.inv = t₀F.inv ≫ p₀ :=
      (Iso.comp_inv_eq t₀G).mpr
        (((Iso.inv_comp_eq t₀F).mpr h₀).symm.trans (Category.assoc _ _ _).symm)
    change p₁ ≫ (t₁G.hom ≫ t₀G.inv) = (t₁F.hom ≫ t₀F.inv) ≫ p₀
    calc
      p₁ ≫ (t₁G.hom ≫ t₀G.inv) = (p₁ ≫ t₁G.hom) ≫ t₀G.inv :=
        (Category.assoc _ _ _).symm
      _ = (t₁F.hom ≫ f₁) ≫ t₀G.inv := congrArg (fun k ↦ k ≫ t₀G.inv) h₁
      _ = t₁F.hom ≫ (f₁ ≫ t₀G.inv) := Category.assoc _ _ _
      _ = t₁F.hom ≫ (t₀F.inv ≫ p₀) := congrArg (fun k ↦ t₁F.hom ≫ k) h₀'
      _ = (t₁F.hom ≫ t₀F.inv) ≫ p₀ := (Category.assoc _ _ _).symm)
  map_id := fun F ↦ by
    apply FaceDescent.Hom.ext
    exact (fiberRestrict C J A ⦋0⦌).map_id F.obj
  map_comp := fun f g ↦ by
    apply FaceDescent.Hom.ext
    exact (fiberRestrict C J A ⦋0⦌).map_comp f.hom g.hom

/-- The functor assembling a cartesian sheaf on `C_total` from a face-descent pair. -/
def ofDescentFunctor : FaceDescent C J A ⥤ Cartesian C J A where
  obj D := ⟨ofDescent C J A D, sorry⟩
  map {D E} α := ObjectProperty.homMk (ofDescentMap C J A α)
  map_id := fun D ↦ by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    ext W
    exact congrArg (fun f ↦ f.hom.app (op W.unop.fiber))
      ((sheafInverseImage C J A (vertexOp W.unop.base.unop)).map_id D.sheaf)
  map_comp := fun α β ↦ by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    ext W
    exact congrArg (fun f ↦ f.hom.app (op W.unop.fiber))
      ((sheafInverseImage C J A (vertexOp W.unop.base.unop)).map_comp α.hom β.hom)

/-- Component of the unit isomorphism on underlying presheaves. -/
def cartesianUnitPresheaf (F : Cartesian C J A) :
    F.obj.obj ⟶ (ofDescent C J A (toDescent C J A F)).obj where
  app W :=
    ((ι C (op W.unop.base.unop)).sheafPushforwardContinuousObjObjIso A F.obj W.unop.fiber).inv ≫
      (transitionIso C J A F.obj (vertexOp (W.unop.base.unop))).inv.hom.app
        (op (W.unop.fiber))
  naturality := sorry

/-- Component of the inverse unit isomorphism on underlying presheaves. -/
def cartesianUnitPresheafInv (F : Cartesian C J A) :
    (ofDescent C J A (toDescent C J A F)).obj ⟶ F.obj.obj where
  app W :=
    (transitionIso C J A F.obj (vertexOp (W.unop.base.unop))).hom.hom.app
        (op (W.unop.fiber)) ≫
      ((ι C (op W.unop.base.unop)).sheafPushforwardContinuousObjObjIso A F.obj W.unop.fiber).hom
  naturality := by
    intro W Z η
    let e (V : (Grothendieck C)ᵒᵖ) :=
      letI := fiberInclusion_isContinuous C J V.unop.base.unop
      ((ι C V.unop.base).sheafPushforwardContinuousObjObjIso A
        (J := (J V.unop.base).toGrothendieck) F.obj V.unop.fiber).symm ≪≫
        (((sheafToPresheaf (J V.unop.base).toGrothendieck A).mapIso
          (transitionIso C J A F.obj (vertexOp V.unop.base.unop))).app (op V.unop.fiber)).symm
    have h := (cartesianUnitPresheaf C J A F).naturality η
    change F.obj.obj.map η ≫ (e Z).hom =
      (e W).hom ≫ (ofDescent C J A (toDescent C J A F)).obj.map η at h
    change _ ≫ (e Z).inv = (e W).inv ≫ _
    apply (Iso.comp_inv_eq (e Z)).mpr
    erw [Category.assoc, h]
    exact ((e W).inv_hom_id_assoc _).symm

/-- The unit isomorphism on underlying sheaves of the cartesian / face-descent equivalence. -/
def cartesianUnitSheafIso (F : Cartesian C J A) :
    F.obj ≅ ofDescent C J A (toDescent C J A F) :=
  { hom := ObjectProperty.homMk (cartesianUnitPresheaf C J A F)
    inv := ObjectProperty.homMk (cartesianUnitPresheafInv C J A F)
    hom_inv_id := by
      apply ObjectProperty.hom_ext
      ext W
      let e := ((sheafToPresheaf (J W.unop.base).toGrothendieck A).mapIso
        (transitionIso C J A F.obj (vertexOp W.unop.base.unop))).app (op W.unop.fiber)
      letI := fiberInclusion_isContinuous C J W.unop.base.unop
      let i := (ι C W.unop.base).sheafPushforwardContinuousObjObjIso A
        (J := (J W.unop.base).toGrothendieck) F.obj W.unop.fiber
      change (i.inv ≫ e.inv) ≫ (e.hom ≫ i.hom) = 𝟙 _
      simp
    inv_hom_id := by
      apply ObjectProperty.hom_ext
      ext W
      let e := ((sheafToPresheaf (J W.unop.base).toGrothendieck A).mapIso
        (transitionIso C J A F.obj (vertexOp W.unop.base.unop))).app (op W.unop.fiber)
      letI := fiberInclusion_isContinuous C J W.unop.base.unop
      let i := (ι C W.unop.base).sheafPushforwardContinuousObjObjIso A
        (J := (J W.unop.base).toGrothendieck) F.obj W.unop.fiber
      change (e.hom ≫ i.hom) ≫ (i.inv ≫ e.inv) = 𝟙 _
      simp }

/-- The unit isomorphism of the cartesian / face-descent equivalence, at an object `F`. -/
def cartesianUnitApp (F : Cartesian C J A) :
    F ≅ (ofDescentFunctor C J A).obj ((toDescentFunctor C J A).obj F) :=
  (cartesianProperty C J A).isoMk (cartesianUnitSheafIso C J A F)

/-- The unit natural isomorphism `𝟭 ≅ toDescentFunctor ⋙ ofDescentFunctor`. -/
def cartesianUnitIso :
    𝟭 (Cartesian C J A) ≅ toDescentFunctor C J A ⋙ ofDescentFunctor C J A :=
  NatIso.ofComponents (fun F ↦ cartesianUnitApp C J A F) (by
    intro F G f
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    ext W
    have h := sheafTransition_naturality_via_adjunction C J A (vertexOp W.unop.base.unop) f.hom
    have hi : (fiberRestrict C J A W.unop.base.unop).map f.hom ≫
        (transitionIso C J A G.obj (vertexOp W.unop.base.unop)).inv =
      (transitionIso C J A F.obj (vertexOp W.unop.base.unop)).inv ≫
        (sheafInverseImage C J A (vertexOp W.unop.base.unop)).map
          ((fiberRestrict C J A ⦋0⦌).map f.hom) := by
      apply (Iso.comp_inv_eq _).mpr
      erw [Category.assoc, h]
      exact ((transitionIso C J A F.obj (vertexOp W.unop.base.unop)).inv_hom_id_assoc _).symm
    have hi' := congrArg (fun k ↦ k.hom.app (op W.unop.fiber)) hi
    change f.hom.hom.app W ≫
        (𝟙 _ ≫ (transitionIso C J A G.obj (vertexOp W.unop.base.unop)).inv.hom.app
          (op W.unop.fiber)) =
      (𝟙 _ ≫ (transitionIso C J A F.obj (vertexOp W.unop.base.unop)).inv.hom.app
        (op W.unop.fiber)) ≫
        ((sheafInverseImage C J A (vertexOp W.unop.base.unop)).map
          ((fiberRestrict C J A ⦋0⦌).map f.hom)).hom.app (op W.unop.fiber)
    simp only [Category.id_comp]
    exact hi')

/-- Comparison of the degree-zero restriction of `ofDescent D` with `(f_{τ^0_0})⁻¹ F`. -/
def ofDescentComponentZeroIso (D : FaceDescent C J A) :
    (fiberRestrict C J A ⦋0⦌).obj (ofDescent C J A D) ≅
      (sheafInverseImage C J A (vertexOp ⦋0⦌)).obj D.sheaf :=
  { hom := ObjectProperty.homMk
      { app := fun V ↦ ((ι C (op ⦋0⦌)).sheafPushforwardContinuousObjObjIso A (ofDescent C J A D) V.unop).hom
        naturality := sorry }
    inv := ObjectProperty.homMk
      { app := fun V ↦ ((ι C (op ⦋0⦌)).sheafPushforwardContinuousObjObjIso A (ofDescent C J A D) V.unop).inv
        naturality := sorry }
    hom_inv_id := by
      apply ObjectProperty.hom_ext
      ext V
      exact Iso.hom_inv_id _
    inv_hom_id := by
      apply ObjectProperty.hom_ext
      ext V
      exact Iso.inv_hom_id _ }

/-- Identification of `(f_{τ^0_0})⁻¹ F` with `F` via `τ^0_0 = id`. -/
def vertexOpZeroIso (D : FaceDescent C J A) :
    (sheafInverseImage C J A (vertexOp ⦋0⦌)).obj D.sheaf ≅ D.sheaf :=
  (recodeInverseImage C J A SimplexCategory.const_eq_id).app D.sheaf ≪≫
    (inverseImageIdIso C J A ⦋0⦌).app D.sheaf

/-- The counit isomorphism of the cartesian / face-descent equivalence, at a pair `D`. -/
def cartesianCounitApp (D : FaceDescent C J A) :
    (toDescentFunctor C J A).obj ((ofDescentFunctor C J A).obj D) ≅ D :=
  { hom :=
      FaceDescent.homMk
        ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) sorry
    inv :=
      FaceDescent.homMk
        ((vertexOpZeroIso C J A D).inv ≫ (ofDescentComponentZeroIso C J A D).inv) sorry
    hom_inv_id := by
      apply FaceDescent.Hom.ext
      change ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) ≫
        ((vertexOpZeroIso C J A D).inv ≫ (ofDescentComponentZeroIso C J A D).inv) = 𝟙 _
      simp
    inv_hom_id := by
      apply FaceDescent.Hom.ext
      change ((vertexOpZeroIso C J A D).inv ≫ (ofDescentComponentZeroIso C J A D).inv) ≫
        ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) = 𝟙 _
      simp }

/-- The counit natural isomorphism `ofDescentFunctor ⋙ toDescentFunctor ≅ 𝟭`. -/
def cartesianCounitIso :
    ofDescentFunctor C J A ⋙ toDescentFunctor C J A ≅ 𝟭 (FaceDescent C J A) :=
  NatIso.ofComponents (fun D ↦ cartesianCounitApp C J A D) (by
    intro D E α
    apply FaceDescent.Hom.ext
    change (fiberRestrict C J A ⦋0⦌).map (ofDescentMap C J A α) ≫
        ((ofDescentComponentZeroIso C J A E).hom ≫ (vertexOpZeroIso C J A E).hom) =
      ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) ≫ α.hom
    have h : (fiberRestrict C J A ⦋0⦌).map (ofDescentMap C J A α) ≫
        (ofDescentComponentZeroIso C J A E).hom =
        (ofDescentComponentZeroIso C J A D).hom ≫
          (sheafInverseImage C J A (vertexOp ⦋0⦌)).map α.hom := by
      apply ObjectProperty.hom_ext
      ext V
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      simp only [Category.id_comp, Category.comp_id]
      rfl
    erw [← Category.assoc, h, Category.assoc]
    have hz : (sheafInverseImage C J A (vertexOp ⦋0⦌)).map α.hom ≫
        (vertexOpZeroIso C J A E).hom = (vertexOpZeroIso C J A D).hom ≫ α.hom :=
      ((recodeInverseImage C J A SimplexCategory.const_eq_id) ≪≫
        (inverseImageIdIso C J A ⦋0⦌)).hom.naturality α.hom
    simpa only [Category.assoc] using
      congrArg (fun k ↦ (ofDescentComponentZeroIso C J A D).hom ≫ k) hz)

/-- Cartesian sheaves on `C_total` with coefficients in `A` are equivalent to face-descent
pairs `(F, α)`. -/
def cartesianEquivalence : Cartesian C J A ≌ FaceDescent C J A :=
  Equivalence.mk (toDescentFunctor C J A) (ofDescentFunctor C J A)
    (cartesianUnitIso C J A) (cartesianCounitIso C J A)

/-- The forward functor of `cartesianEquivalence` extracts the pair `(F_0, α)`. -/
theorem cartesianEquivalence_functor :
    (cartesianEquivalence C J A).functor = toDescentFunctor C J A :=
  rfl

/-- The inverse functor of `cartesianEquivalence` assembles a cartesian sheaf from a pair
`(F, α)`. -/
theorem cartesianEquivalence_inverse :
    (cartesianEquivalence C J A).inverse = ofDescentFunctor C J A :=
  rfl

end CategoryTheory.Grothendieck.Sheaf
