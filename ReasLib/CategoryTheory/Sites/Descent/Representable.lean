module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.CategoryTheory.Limits.Over.Products
public import ReasLib.CategoryTheory.Sites.Sheaf.Hom
public import ReasLib.CategoryTheory.Sites.Descent.Slice

/-!
# Representable descent on a subcanonical site

The glued sheaf is the coequalizer of the two maps from the coproduct of pairwise-overlap
representables to the coproduct of the local representables.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.GrothendieckTopology.RepresentableDescent

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable (J : GrothendieckTopology C) [J.Subcanonical]
variable {S : C} {I : Type (max u v)} {X : I → C} (p : ∀ i, X i ⟶ S)

/-- A sheaf is locally representable along `p` when its product with each representable
`h_(X i)` is representable on the slice over `S`. -/
def locallyRepresentableAlong (p : ∀ i, X i ⟶ S) :
    ObjectProperty (Sheaf (J.over S) (Type (max u v))) :=
  fun F ↦ ∀ i, ((J.over S).uliftYoneda.{max u v}).essImage
    (Limits.prod ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i))) F)

/-- Membership in `locallyRepresentableAlong J p` is the componentwise representability of
the products with the covering representables. -/
theorem mem_locallyRepresentableAlong_iff
    (F : Sheaf (J.over S) (Type (max u v))) :
    locallyRepresentableAlong J p F ↔
      ∀ i, ((J.over S).uliftYoneda.{max u v}).essImage
        (Limits.prod ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i))) F) := Iff.rfl

/-- The full subcategory of sheaves locally representable along `p`. -/
abbrev LocallyRepresentableAlong :=
  (locallyRepresentableAlong J p).FullSubcategory

/-- The object of `C` underlying the overlap of `X i` and `X j` over `S`. -/
abbrev overlapBaseObject (i j : I) : C := Limits.pullback (p i) (p j)

/-- The structural arrow from the overlap of `X i` and `X j` to `S`. -/
abbrev overlapToBase (i j : I) : overlapBaseObject p i j ⟶ S :=
  pullback.fst (p i) (p j) ≫ p i

/-- The second projection of an overlap has the same composite to the base as the first. -/
theorem overlap_snd_comp (i j : I) :
    pullback.snd (p i) (p j) ≫ p j = overlapToBase p i j := pullback.condition.symm

/-- The first projection of an overlap has the defining composite to the base. -/
theorem overlap_fst_comp (i j : I) :
    pullback.fst (p i) (p j) ≫ p i = overlapToBase p i j := rfl

/-- The object over `S` represented by the `i`th component of a slice descent datum. -/
def localObject (D : Over.pseudofunctor.DescentData p) (i : I) : Over S :=
  (Over.map (p i)).obj (D.obj i)

/-- The left component of a descent datum, restricted to the overlap and viewed over `S`. -/
def overlapObject (D : Over.pseudofunctor.DescentData p) (i j : I) : Over S :=
  (Over.map (overlapToBase p i j)).obj
    ((Over.pullback (pullback.fst (p i) (p j))).obj (D.obj i))

set_option backward.isDefEq.respectTransparency false in
/-- The overlap projection to the left local object commutes with the structure maps to `S`. -/
theorem overlapToLeft_comm (D : Over.pseudofunctor.DescentData p) (i j : I) :
    pullback.fst (D.obj i).hom (pullback.fst (p i) (p j)) ≫
        (localObject p D i).hom = (overlapObject p D i j).hom := by
  change pullback.fst (D.obj i).hom (pullback.fst (p i) (p j)) ≫
      ((D.obj i).hom ≫ p i) =
    pullback.snd (D.obj i).hom (pullback.fst (p i) (p j)) ≫
      (pullback.fst (p i) (p j) ≫ p i)
  exact pullback.condition_assoc (f := (D.obj i).hom)
    (g := pullback.fst (p i) (p j)) (p i)

/-- The canonical map from the overlap object to the left local object. -/
def overlapToLeft (D : Over.pseudofunctor.DescentData p) (i j : I) :
    overlapObject p D i j ⟶ localObject p D i :=
  Over.homMk (pullback.fst (D.obj i).hom (pullback.fst (p i) (p j)))
    (overlapToLeft_comm p D i j)

set_option backward.isDefEq.respectTransparency false in
/-- The descent comparison on an overlap, followed by its projection to the right component,
commutes with the structure maps to `S`. -/
theorem overlapToRight_comm (D : Over.pseudofunctor.DescentData p) (i j : I) :
    ((D.hom (overlapToBase p i j) (pullback.fst (p i) (p j))
        (pullback.snd (p i) (p j)) (overlap_fst_comp p i j)
          (overlap_snd_comp p i j)).left ≫
        pullback.fst (D.obj j).hom (pullback.snd (p i) (p j))) ≫
        (localObject p D j).hom = (overlapObject p D i j).hom := by
  dsimp only [localObject, overlapObject, Over.map_obj_hom]
  simp only [Category.assoc]
  rw [pullback.condition_assoc, overlap_snd_comp, ← Category.assoc]
  exact congrArg (fun f ↦ f ≫ overlapToBase p i j)
    (Over.w (D.hom (overlapToBase p i j) (pullback.fst (p i) (p j))
      (pullback.snd (p i) (p j)) (overlap_fst_comp p i j) (overlap_snd_comp p i j)))

/-- The canonical map from the overlap object to the right local object, using the descent
comparison. -/
def overlapToRight (D : Over.pseudofunctor.DescentData p) (i j : I) :
    overlapObject p D i j ⟶ localObject p D j :=
  Over.homMk
    ((D.hom (overlapToBase p i j) (pullback.fst (p i) (p j))
        (pullback.snd (p i) (p j)) (overlap_fst_comp p i j)
          (overlap_snd_comp p i j)).left ≫
      pullback.fst (D.obj j).hom (pullback.snd (p i) (p j)))
    (overlapToRight_comm p D i j)

/-- The representable sheaf associated to the `i`th local object of a descent datum. -/
abbrev localSheaf (D : Over.pseudofunctor.DescentData p) (i : I) :
    Sheaf (J.over S) (Type (max u v)) :=
  (J.over S).uliftYoneda.{max u v}.obj (localObject p D i)

/-- The representable sheaf associated to a pairwise overlap object. -/
abbrev overlapSheaf (D : Over.pseudofunctor.DescentData p) (ij : I × I) :
    Sheaf (J.over S) (Type (max u v)) :=
  (J.over S).uliftYoneda.{max u v}.obj (overlapObject p D ij.1 ij.2)

/-- The first relation map in the representable coequalizer attached to descent data. -/
def relationFst (D : Over.pseudofunctor.DescentData p) :
    ∐ (overlapSheaf J p D) ⟶ ∐ (localSheaf J p D) :=
  Sigma.desc (fun ij ↦
    (J.over S).uliftYoneda.{max u v}.map (overlapToLeft p D ij.1 ij.2) ≫
      Sigma.ι (localSheaf J p D) ij.1)

/-- The second relation map in the representable coequalizer attached to descent data. -/
def relationSnd (D : Over.pseudofunctor.DescentData p) :
    ∐ (overlapSheaf J p D) ⟶ ∐ (localSheaf J p D) :=
  Sigma.desc (fun ij ↦
    (J.over S).uliftYoneda.{max u v}.map (overlapToRight p D ij.1 ij.2) ≫
      Sigma.ι (localSheaf J p D) ij.2)

/-- The sheaf glued from representable descent data, defined as the coequalizer of the overlap relation. -/
def gluedSheaf (D : Over.pseudofunctor.DescentData p) :
    Sheaf (J.over S) (Type (max u v)) :=
  coequalizer (relationFst J p D) (relationSnd J p D)

/-- The canonical inclusion of a local representable in the glued coequalizer. -/
def localInclusion (D : Over.pseudofunctor.DescentData p) (i : I) :
    localSheaf J p D i ⟶ gluedSheaf J p D :=
  Sigma.ι (localSheaf J p D) i ≫ coequalizer.π (relationFst J p D) (relationSnd J p D)

/-- The two overlap projections have equal composites with the local inclusions. -/
theorem overlap_localInclusion (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (J.over S).uliftYoneda.{max u v}.map (overlapToLeft p D i j) ≫
        localInclusion J p D i =
      (J.over S).uliftYoneda.{max u v}.map (overlapToRight p D i j) ≫
        localInclusion J p D j := by
  have h := congrArg (fun f ↦ Sigma.ι (overlapSheaf J p D) (i, j) ≫ f)
    (coequalizer.condition (relationFst J p D) (relationSnd J p D))
  simpa only [relationFst, relationSnd, localInclusion, gluedSheaf, Sigma.ι_desc_assoc,
    Category.assoc] using h

/-- A descent morphism acts on an overlap by pullback of its left component. -/
def overlapMap {D E : Over.pseudofunctor.DescentData p} (φ : D ⟶ E) (i j : I) :
    overlapObject p D i j ⟶ overlapObject p E i j :=
  (Over.map (overlapToBase p i j)).map
    ((Over.pullback (pullback.fst (p i) (p j))).map (φ.hom i))

set_option backward.isDefEq.respectTransparency false in
/-- The overlap map commutes with the left projection. -/
theorem overlapMap_toLeft {D E : Over.pseudofunctor.DescentData p}
    (φ : D ⟶ E) (i j : I) :
    overlapMap p φ i j ≫ overlapToLeft p E i j =
      overlapToLeft p D i j ≫ (Over.map (p i)).map (φ.hom i) := by
  apply Over.OverMorphism.ext
  simp [overlapMap, overlapToLeft, Over.pullback_map_left]

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of a descent morphism with transitions gives the right projection square. -/
theorem overlapMap_toRight {D E : Over.pseudofunctor.DescentData p}
    (φ : D ⟶ E) (i j : I) :
    overlapMap p φ i j ≫ overlapToRight p E i j =
      overlapToRight p D i j ≫ (Over.map (p j)).map (φ.hom j) := by
  apply Over.OverMorphism.ext
  have h := congrArg (fun f ↦ f.left ≫
      pullback.fst (E.obj j).hom (pullback.snd (p i) (p j)))
    (φ.comm (overlapToBase p i j) (pullback.fst (p i) (p j))
      (pullback.snd (p i) (p j)) (overlap_fst_comp p i j) (overlap_snd_comp p i j))
  change
    (((Over.pullback (pullback.fst (p i) (p j))).map (φ.hom i)).left ≫
      (E.hom (overlapToBase p i j) (pullback.fst (p i) (p j))
        (pullback.snd (p i) (p j)) _ _).left) ≫ _ =
    ((D.hom (overlapToBase p i j) (pullback.fst (p i) (p j))
        (pullback.snd (p i) (p j)) _ _).left ≫
      ((Over.pullback (pullback.snd (p i) (p j))).map (φ.hom j)).left) ≫ _ at h
  simpa [overlapMap, overlapToRight, Over.pullback_map_left, Category.assoc,
    pullback.lift_fst] using h

/-- A morphism of descent data induces maps between its local representable sheaves. -/
def localMap {D E : Over.pseudofunctor.DescentData p} (φ : D ⟶ E) (i : I) :
    localSheaf J p D i ⟶ localSheaf J p E i :=
  (J.over S).uliftYoneda.{max u v}.map ((Over.map (p i)).map (φ.hom i))

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct of the local maps coequalizes the two overlap relations. -/
theorem localMap_coequalizes {D E : Over.pseudofunctor.DescentData p} (φ : D ⟶ E) :
    relationFst J p D ≫ Limits.Sigma.map (localMap J p φ) ≫
        coequalizer.π (relationFst J p E) (relationSnd J p E) =
      relationSnd J p D ≫ Limits.Sigma.map (localMap J p φ) ≫
        coequalizer.π (relationFst J p E) (relationSnd J p E) := by
  apply Sigma.hom_ext
  rintro ⟨i, j⟩
  simp only [relationFst, relationSnd, Sigma.ι_desc_assoc, Category.assoc,
    Sigma.ι_map_assoc]
  change (J.over S).uliftYoneda.map (overlapToLeft p D i j) ≫
      localMap J p φ i ≫ localInclusion J p E i =
    (J.over S).uliftYoneda.map (overlapToRight p D i j) ≫
      localMap J p φ j ≫ localInclusion J p E j
  dsimp only [localMap]
  have hl := congrArg (fun f ↦ (J.over S).uliftYoneda.{max u v}.map f ≫
      localInclusion J p E i) (overlapMap_toLeft p φ i j)
  have hr := congrArg (fun f ↦ (J.over S).uliftYoneda.{max u v}.map f ≫
      localInclusion J p E j) (overlapMap_toRight p φ i j)
  simp only [Functor.map_comp, Category.assoc] at hl hr
  exact hl.symm.trans ((congrArg
    (fun f ↦ (J.over S).uliftYoneda.{max u v}.map (overlapMap p φ i j) ≫ f)
    (overlap_localInclusion J p E i j)).trans hr)

/-- The morphism of glued sheaves induced by a morphism of descent data. -/
def gluedMap {D E : Over.pseudofunctor.DescentData p} (φ : D ⟶ E) :
    gluedSheaf J p D ⟶ gluedSheaf J p E :=
  coequalizer.desc
    (Limits.Sigma.map (localMap J p φ) ≫
      coequalizer.π (relationFst J p E) (relationSnd J p E))
    (localMap_coequalizes J p φ)

/-- Gluing a descent morphism commutes with each local inclusion. -/
@[reassoc]
theorem localInclusion_naturality {D E : Over.pseudofunctor.DescentData p}
    (φ : D ⟶ E) (i : I) :
    localInclusion J p D i ≫ gluedMap J p φ =
      localMap J p φ i ≫ localInclusion J p E i := by
  simp [localInclusion, gluedMap, gluedSheaf, Category.assoc, coequalizer.π_desc]

set_option backward.isDefEq.respectTransparency false in
/-- The glued map associated to an identity descent morphism is the identity. -/
theorem gluedMap_id (D : Over.pseudofunctor.DescentData p) :
    gluedMap J p (𝟙 D) = 𝟙 (gluedSheaf J p D) := by
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro i
  simp [gluedMap, localMap, gluedSheaf, localSheaf, localObject, Category.assoc, coequalizer.π_desc, coequalizer.π_desc_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Glued maps preserve composition of descent morphisms. -/
theorem gluedMap_comp {D E F : Over.pseudofunctor.DescentData p}
    (φ : D ⟶ E) (ψ : E ⟶ F) :
    gluedMap J p (φ ≫ ψ) = gluedMap J p φ ≫ gluedMap J p ψ := by
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro i
  simp [gluedMap, localMap, gluedSheaf, localSheaf, localObject, Category.assoc, coequalizer.π_desc, coequalizer.π_desc_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Iterated pullback preserves the projection to the original object. -/
@[reassoc] private theorem comparison_pullbackComp_hom_fst {Z Y B : C} (g : Z ⟶ Y)
    (a : Y ⟶ B) (V : Over B) :
    ((Over.pullbackComp g a).hom.app V).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst V.hom (g ≫ a) := by
  have h := congrArg (fun k => k.left) (conjugateEquiv_counit
    (Over.mapPullbackAdj (g ≫ a))
    ((Over.mapPullbackAdj g).comp (Over.mapPullbackAdj a))
    (Over.mapComp g a).inv V)
  simpa [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app, Category.assoc,
    pullback.lift_fst, pullback.lift_snd] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse iterated-pullback comparison preserves the original projection. -/
@[reassoc] private theorem comparison_pullbackComp_inv_fst {Z Y B : C} (g : Z ⟶ Y)
    (a : Y ⟶ B) (V : Over B) :
    ((Over.pullbackComp g a).inv.app V).left ≫ pullback.fst V.hom (g ≫ a) =
      pullback.fst _ _ ≫ pullback.fst V.hom a := by
  rw [← comparison_pullbackComp_hom_fst g a V]
  simp only [← Category.assoc, ← Over.comp_left, ← NatTrans.comp_app,
    Iso.inv_hom_id, NatTrans.id_app, Over.id_left, Category.id_comp]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a slice morphism commutes with projection to its target object. -/
@[reassoc] private theorem comparison_pullHom_fst {Z Y A B : C}
    {V : Over A} {W : Over B} {a : Y ⟶ A} {b : Y ⟶ B}
    (φ : (Over.pullback a).obj V ⟶ (Over.pullback b).obj W) (g : Z ⟶ Y) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Over.pseudofunctor)
      φ g (g ≫ a) (g ≫ b)).left ≫ pullback.fst W.hom (g ≫ b) =
    ((Over.pullbackComp g a).hom.app V).left ≫
      pullback.fst (pullback.snd V.hom a) g ≫ φ.left ≫ pullback.fst W.hom b := by
  have hp :
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Over.pseudofunctor)
        φ g (g ≫ a) (g ≫ b) =
      ((Over.pullbackComp g a).hom.app V) ≫ (Over.pullback g).map φ ≫
        ((Over.pullbackComp g b).inv.app W) := by
    simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
      Quiver.Hom.comp_toLoc, op_comp, Pseudofunctor.mapComp'_eq_mapComp]
    all_goals rfl
  rw [hp]
  simp only [Over.comp_left, Category.assoc]
  rw [comparison_pullbackComp_inv_fst]
  simp [Over.pullback_map_left, Category.assoc, pullback.lift_fst, pullback.lift_snd]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The same underlying source map gives the same target map before and after base change. -/
private theorem comparison_pullHom_section {T Z Y A B : C}
    {V : Over A} {W : Over B} {a : Y ⟶ A} {b : Y ⟶ B}
    (φ : (Over.pullback a).obj V ⟶ (Over.pullback b).obj W) (g : Z ⟶ Y)
    (ga : Z ⟶ A) (gb : Z ⟶ B) (hga : g ≫ a = ga) (hgb : g ≫ b = gb)
    (l : T ⟶ Limits.pullback V.hom a) (n : T ⟶ Limits.pullback V.hom ga)
    (hbase : n ≫ pullback.snd V.hom ga ≫ g = l ≫ pullback.snd V.hom a)
    (hfst : n ≫ pullback.fst V.hom ga = l ≫ pullback.fst V.hom a) :
    n ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Over.pseudofunctor)
      φ g ga gb hga hgb).left ≫ pullback.fst W.hom gb =
    l ≫ φ.left ≫ pullback.fst W.hom b := by
  subst ga gb
  let e : Limits.pullback V.hom (g ≫ a) ⟶ Limits.pullback (pullback.snd V.hom a) g :=
    ((Over.pullbackComp g a).hom.app V).left
  have he : e ≫ pullback.fst (pullback.snd V.hom a) g ≫ pullback.fst V.hom a =
      pullback.fst V.hom (g ≫ a) := comparison_pullbackComp_hom_fst g a V
  have heq : n ≫ e ≫ pullback.fst (pullback.snd V.hom a) g = l := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, he] using hfst
    · have hw := Over.w ((Over.pullbackComp g a).hom.app V)
      change e ≫ pullback.snd (pullback.snd V.hom a) g =
        pullback.snd V.hom (g ≫ a) at hw
      simpa only [Category.assoc, pullback.condition, reassoc_of% hw] using hbase
  have h := congrArg (n ≫ ·) (comparison_pullHom_fst φ g)
  change n ≫ _ = n ≫ e ≫ pullback.fst (pullback.snd V.hom a) g ≫
    φ.left ≫ pullback.fst W.hom b at h
  exact h.trans (by
    have h' := congrArg (· ≫ φ.left ≫ pullback.fst W.hom b) heq
    simpa only [Category.assoc] using h')

/-- Transport a section between two members of a descent datum over the same test object.
The map is the given descent comparison applied to the tautological pullback section. -/
def sectionTransport (D : Over.pseudofunctor.DescentData p) {T : C} (q : T ⟶ S)
    {j i : I} (a : T ⟶ X j) (b : T ⟶ X i)
    (ha : a ≫ p j = q) (hb : b ≫ p i = q)
    (s : T ⟶ (D.obj j).left) (hs : s ≫ (D.obj j).hom = a) :
    T ⟶ (D.obj i).left :=
  pullback.lift s (𝟙 T) (by simpa using hs) ≫
    (D.hom q a b ha hb).left ≫ pullback.fst (D.obj i).hom b

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport preserves the specified map to the target covering member. -/
theorem sectionTransport_comm (D : Over.pseudofunctor.DescentData p) {T : C}
    (q : T ⟶ S) {j i : I} (a : T ⟶ X j) (b : T ⟶ X i)
    (ha : a ≫ p j = q) (hb : b ≫ p i = q)
    (s : T ⟶ (D.obj j).left) (hs : s ≫ (D.obj j).hom = a) :
    sectionTransport p D q a b ha hb s hs ≫ (D.obj i).hom = b := by
  have hw := Over.w (D.hom q a b ha hb)
  change (D.hom q a b ha hb).left ≫ pullback.snd (D.obj i).hom b =
    pullback.snd (D.obj j).hom a at hw
  simp only [sectionTransport, Category.assoc, pullback.condition,
    reassoc_of% hw, pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp, Quiver.Hom.toLoc, Quiver.Hom.unop_op]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback section underlying transport is the original section followed by the
specified descent comparison. -/
theorem sectionTransport_lift (D : Over.pseudofunctor.DescentData p) {T : C}
    (q : T ⟶ S) {j i : I} (a : T ⟶ X j) (b : T ⟶ X i)
    (ha : a ≫ p j = q) (hb : b ≫ p i = q)
    (s : T ⟶ (D.obj j).left) (hs : s ≫ (D.obj j).hom = a) :
    pullback.lift (sectionTransport p D q a b ha hb s hs) (𝟙 T)
        (by simpa using sectionTransport_comm p D q a b ha hb s hs) =
      pullback.lift s (𝟙 T) (by simpa using hs) ≫ (D.hom q a b ha hb).left := by
  apply pullback.hom_ext
  · simp [sectionTransport, pullback.lift_fst]
  · have hw := Over.w (D.hom q a b ha hb)
    change (D.hom q a b ha hb).left ≫ pullback.snd (D.obj i).hom b =
      pullback.snd (D.obj j).hom a at hw
    simp [Category.assoc, hw, pullback.lift_snd]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization of descent comparisons acts as the identity on sections. -/
theorem sectionTransport_self (D : Over.pseudofunctor.DescentData p) {T : C}
    (q : T ⟶ S) {i : I} (a : T ⟶ X i) (ha : a ≫ p i = q)
    (s : T ⟶ (D.obj i).left) (hs : s ≫ (D.obj i).hom = a) :
    sectionTransport p D q a a ha ha s hs = s := by
  have h := congrArg (fun (k : (Over.pullback a).obj (D.obj i) ⟶
      (Over.pullback a).obj (D.obj i)) =>
    pullback.lift s (𝟙 T) (by simpa using hs) ≫
      k.left ≫ pullback.fst (D.obj i).hom a) (D.hom_self q a ha)
  dsimp only [Over.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Functor.toCatHom] at h
  erw [Over.id_left] at h
  erw [Category.id_comp (pullback.fst (D.obj i).hom a), pullback.lift_fst] at h
  simpa only [sectionTransport, Over.id_left, Category.id_comp, pullback.lift_fst,
    Quiver.Hom.toLoc, Quiver.Hom.unop_op] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cocycle for descent comparisons gives composition of transported sections. -/
theorem sectionTransport_comp (D : Over.pseudofunctor.DescentData p) {T : C}
    (q : T ⟶ S) {j k i : I} (a : T ⟶ X j) (b : T ⟶ X k) (c : T ⟶ X i)
    (ha : a ≫ p j = q) (hb : b ≫ p k = q) (hc : c ≫ p i = q)
    (s : T ⟶ (D.obj j).left) (hs : s ≫ (D.obj j).hom = a) :
    sectionTransport p D q b c hb hc (sectionTransport p D q a b ha hb s hs)
        (sectionTransport_comm p D q a b ha hb s hs) =
      sectionTransport p D q a c ha hc s hs := by
  change pullback.lift _ (𝟙 T) _ ≫ (D.hom q b c hb hc).left ≫ _ = _
  rw [sectionTransport_lift]
  have h := congrArg (fun (k : (Over.pullback a).obj (D.obj j) ⟶
      (Over.pullback c).obj (D.obj i)) =>
    pullback.lift s (𝟙 T) (by simpa using hs) ≫
      k.left ≫ pullback.fst (D.obj i).hom c) (D.hom_comp q a b c ha hb hc)
  dsimp only [Over.pseudofunctor, LocallyDiscrete.mkPseudofunctor,
    pseudofunctorOfIsLocallyDiscrete, Functor.toCatHom] at h
  erw [Over.comp_left] at h
  simpa only [sectionTransport, Over.comp_left, Category.assoc, Quiver.Hom.toLoc, Quiver.Hom.unop_op] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of sections commutes with a change of test object. -/
theorem sectionTransport_baseChange (D : Over.pseudofunctor.DescentData p) {T U : C}
    (q : T ⟶ S) (r : U ⟶ S) (g : U ⟶ T) (hg : g ≫ q = r)
    {j i : I} (a : T ⟶ X j) (b : T ⟶ X i)
    (ha : a ≫ p j = q) (hb : b ≫ p i = q)
    (a' : U ⟶ X j) (b' : U ⟶ X i)
    (hga : g ≫ a = a') (hgb : g ≫ b = b')
    (s : T ⟶ (D.obj j).left) (hs : s ≫ (D.obj j).hom = a) :
    sectionTransport p D r a' b' (by rw [← hga, Category.assoc, ha, hg])
        (by rw [← hgb, Category.assoc, hb, hg]) (g ≫ s)
        (by rw [Category.assoc, hs, hga]) =
      g ≫ sectionTransport p D q a b ha hb s hs := by
  have hp := D.pullHom_hom g q r hg a b ha hb a' b' hga hgb
  have h := comparison_pullHom_section (D.hom q a b ha hb) g a' b' hga hgb
    (g ≫ pullback.lift s (𝟙 T) (by simpa using hs))
    (pullback.lift (g ≫ s) (𝟙 U) (by simp [Category.assoc, hs, hga]))
    (by simp [pullback.lift_snd, Category.assoc])
    (by simp [pullback.lift_fst, Category.assoc])
  rw [hp] at h
  simpa only [sectionTransport, Category.assoc, Quiver.Hom.toLoc, Quiver.Hom.unop_op] using h

/-- The product of a local descent object with the `i`th covering object. -/
abbrev localPair (D : Over.pseudofunctor.DescentData p) (i j : I) : Over S :=
  Limits.prod (localObject p D j) (Over.mk (p i))

/-- The projection of a local pair to the `i`th covering object. -/
abbrev localPairToCover (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (localPair p D i j).left ⟶ X i :=
  (prod.snd : localPair p D i j ⟶ Over.mk (p i)).left

/-- The projection of a local pair through the `j`th local descent object. -/
abbrev localPairToLocalBase (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (localPair p D i j).left ⟶ X j :=
  (prod.fst : localPair p D i j ⟶ localObject p D j).left ≫ (D.obj j).hom

/-- The first local-pair projection has the required composite to the base. -/
theorem localPairToCover_comp (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairToCover p D i j ≫ p i = (localPair p D i j).hom :=
  Over.w (prod.snd : localPair p D i j ⟶ Over.mk (p i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The second local-pair projection has the required composite to the base. -/
theorem localPairToLocalBase_comp
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairToLocalBase p D i j ≫ p j = (localPair p D i j).hom := by
  dsimp only [localPairToLocalBase]
  rw [Category.assoc]
  exact Over.w (prod.fst : localPair p D i j ⟶ localObject p D j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first projection of a local pair defines a morphism over the `j`th covering object. -/
theorem localPairSectionOver_comm
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (prod.fst : localPair p D i j ⟶ localObject p D j).left ≫ (D.obj j).hom =
      ((Over.map (localPairToLocalBase p D i j)).obj
        (Over.mk (𝟙 (localPair p D i j).left))).hom := by
  exact (Category.id_comp (localPairToLocalBase p D i j)).symm

/-- The tautological section of the pullback of the `j`th local descent object. -/
def localPairSectionOver
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (Over.map (localPairToLocalBase p D i j)).obj
        (Over.mk (𝟙 (localPair p D i j).left)) ⟶ D.obj j :=
  Over.homMk (prod.fst : localPair p D i j ⟶ localObject p D j).left
    (localPairSectionOver_comm p D i j)

/-- Descent transports the tautological `j`th section to an `i`th local section. -/
noncomputable def localPairToDescentObject
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (localPair p D i j).left ⟶ (D.obj i).left :=
  (((Over.mapPullbackAdj (localPairToCover p D i j)).homEquiv
      (Over.mk (𝟙 (localPair p D i j).left)) (D.obj i)).symm
    ((Over.mapPullbackAdj (localPairToLocalBase p D i j)).homEquiv
        (Over.mk (𝟙 (localPair p D i j).left)) (D.obj j)
        (localPairSectionOver p D i j) ≫
      (D.iso (localPair p D i j).hom
        (localPairToCover p D i j) (localPairToLocalBase p D i j)
        (localPairToCover_comp p D i j) (localPairToLocalBase_comp p D i j)).inv)).left

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The local-pair comparison transports its tautological section by the specified reverse
transition of the descent datum. -/
theorem localPairToDescentObject_eq (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairToDescentObject p D i j =
      sectionTransport p D (localPair p D i j).hom
        (localPairToLocalBase p D i j) (localPairToCover p D i j)
        (localPairToLocalBase_comp p D i j) (localPairToCover_comp p D i j)
        (prod.fst : localPair p D i j ⟶ localObject p D j).left rfl := by
  unfold localPairToDescentObject
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_symm_apply]
  simp only [sectionTransport, Over.comp_left, Over.map_map_left,
    Over.mapPullbackAdj_unit_app, Over.mapPullbackAdj_counit_app, Over.homMk_left,
    Over.pullback_map_left, localPairSectionOver, Pseudofunctor.DescentData.iso_inv]
  simp only [← Category.assoc]
  congr 2
  apply pullback.hom_ext <;>
    simp [Category.assoc, pullback.lift_fst, pullback.lift_snd]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The transported local section commutes with the maps to `S`. -/
theorem localPairToDescentObject_comm
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairToDescentObject p D i j ≫ (localObject p D i).hom =
      (localPair p D i j).hom := by
  dsimp only [localPairToDescentObject, localObject, Over.map_obj_hom]
  rw [← Category.assoc, Over.w]
  exact (congrArg (fun f ↦ f ≫ p i)
    (Category.id_comp (localPairToCover p D i j))).trans
      (localPairToCover_comp p D i j)

/-- A pair consisting of an `i`th-cover map and a `j`th local section transports to the
`i`th local descent object. -/
noncomputable def localPairTransition
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPair p D i j ⟶ localObject p D i :=
  Over.homMk (localPairToDescentObject p D i j)
    (localPairToDescentObject_comm p D i j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a test object, the local-pair comparison is transport of the specified local section. -/
theorem localPairTransition_precomp (D : Over.pseudofunctor.DescentData p) (i j : I)
    (T : Over S) (s : T ⟶ localObject p D j) (a : T ⟶ Over.mk (p i)) :
    (prod.lift s a ≫ localPairTransition p D i j).left =
      sectionTransport p D T.hom (s.left ≫ (D.obj j).hom) a.left
        (by simpa only [localObject, Over.map_obj_hom, Category.assoc] using Over.w s) (Over.w a) s.left rfl := by
  let g := (prod.lift s a).left
  have hga : g ≫ localPairToLocalBase p D i j = s.left ≫ (D.obj j).hom := by
    dsimp only [g, localPairToLocalBase]
    rw [← Category.assoc, ← Over.comp_left, prod.lift_fst]
  have hgb : g ≫ localPairToCover p D i j = a.left := by
    dsimp only [g, localPairToCover]
    rw [← Over.comp_left, prod.lift_snd]
  have h := sectionTransport_baseChange p D (localPair p D i j).hom T.hom g
    (Over.w (prod.lift s a)) (localPairToLocalBase p D i j)
    (localPairToCover p D i j) (localPairToLocalBase_comp p D i j)
    (localPairToCover_comp p D i j) (s.left ≫ (D.obj j).hom) a.left hga hgb
    (prod.fst : localPair p D i j ⟶ localObject p D j).left rfl
  rw [Over.comp_left]
  change g ≫ localPairToDescentObject p D i j = _
  rw [localPairToDescentObject_eq]
  simpa only [g, ← Over.comp_left, prod.lift_fst] using h.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an overlap, transporting the left section gives its specified right section. -/
theorem overlap_sectionTransport (D : Over.pseudofunctor.DescentData p) (j k : I)
    (T : Over S) (t : T ⟶ overlapObject p D j k) :
    sectionTransport p D T.hom
        ((t ≫ overlapToLeft p D j k).left ≫ (D.obj j).hom)
        ((t ≫ overlapToRight p D j k).left ≫ (D.obj k).hom)
        (by simpa only [localObject, Over.map_obj_hom, Category.assoc] using Over.w (t ≫ overlapToLeft p D j k))
        (by simpa only [localObject, Over.map_obj_hom, Category.assoc] using Over.w (t ≫ overlapToRight p D j k))
        (t ≫ overlapToLeft p D j k).left rfl =
      (t ≫ overlapToRight p D j k).left := by
  let φ := D.hom (overlapToBase p j k) (pullback.fst (p j) (p k))
    (pullback.snd (p j) (p k)) (overlap_fst_comp p j k) (overlap_snd_comp p j k)
  let g := t.left ≫ pullback.snd (D.obj j).hom (pullback.fst (p j) (p k))
  let a := (t ≫ overlapToLeft p D j k).left ≫ (D.obj j).hom
  let b := (t ≫ overlapToRight p D j k).left ≫ (D.obj k).hom
  have hga : g ≫ pullback.fst (p j) (p k) = a := by
    dsimp [g, a, overlapToLeft]
    simp only [Category.assoc, pullback.condition]
  have hgb : g ≫ pullback.snd (p j) (p k) = b := by
    have hw := Over.w φ
    change φ.left ≫ pullback.snd (D.obj k).hom (pullback.snd (p j) (p k)) =
      pullback.snd (D.obj j).hom (pullback.fst (p j) (p k)) at hw
    have hc := congrArg (fun f => t.left ≫ φ.left ≫ f)
      (pullback.condition (f := (D.obj k).hom) (g := pullback.snd (p j) (p k)))
    have hw' := congrArg (fun f => t.left ≫ f ≫ pullback.snd (p j) (p k)) hw
    simpa only [g, b, overlapToRight, Over.comp_left, Over.homMk_left,
      Category.assoc] using (hc.trans (by simpa only [Category.assoc] using hw')).symm

  have hg : g ≫ overlapToBase p j k = T.hom := by
    simpa only [g, overlapObject, Over.map_obj_hom, Over.pullback_obj_hom,
      Category.assoc] using Over.w t
  have hp := D.pullHom_hom g (overlapToBase p j k) T.hom hg
    (pullback.fst (p j) (p k)) (pullback.snd (p j) (p k))
    (overlap_fst_comp p j k) (overlap_snd_comp p j k) a b hga hgb
  have h := comparison_pullHom_section φ g a b hga hgb t.left
    (pullback.lift (t ≫ overlapToLeft p D j k).left (𝟙 T.left) (by simp [a]))
    (by simp [g, pullback.lift_snd])
    (by simp [overlapToLeft, pullback.lift_fst])
  change _ ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    (D.hom _ _ _ _ _) g a b hga hgb).left ≫ _ = _ at h
  rw [hp] at h
  simpa only [sectionTransport, a, b, φ, overlapToRight, Over.comp_left,
    Over.homMk_left, Category.assoc, Quiver.Hom.toLoc, Quiver.Hom.unop_op] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Local-pair transitions coequalize the overlap projections before applying Yoneda. -/
theorem localPairTransition_overlap (D : Over.pseudofunctor.DescentData p) (i j k : I)
    (T : Over S) (t : T ⟶ overlapObject p D j k) (a : T ⟶ Over.mk (p i)) :
    prod.lift (t ≫ overlapToLeft p D j k) a ≫ localPairTransition p D i j =
      prod.lift (t ≫ overlapToRight p D j k) a ≫ localPairTransition p D i k := by
  apply Over.OverMorphism.ext
  rw [localPairTransition_precomp, localPairTransition_precomp]
  have h := sectionTransport_comp p D T.hom
    ((t ≫ overlapToLeft p D j k).left ≫ (D.obj j).hom)
    ((t ≫ overlapToRight p D j k).left ≫ (D.obj k).hom) a.left
    (by simpa only [localObject, Over.map_obj_hom, Category.assoc] using Over.w (t ≫ overlapToLeft p D j k))
    (by simpa only [localObject, Over.map_obj_hom, Category.assoc] using Over.w (t ≫ overlapToRight p D j k))
    (Over.w a) (t ≫ overlapToLeft p D j k).left rfl
  simpa only [overlap_sectionTransport] using h.symm

/-- The sheaf morphism induced by the local-pair descent transition. -/
noncomputable def localPairSheafMap
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    Limits.prod (localSheaf J p D j)
        ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i))) ⟶
      localSheaf J p D i :=
  (PreservesLimitPair.iso
      (J.over S).uliftYoneda.{max u v} (localObject p D j) (Over.mk (p i))).inv ≫
    (J.over S).uliftYoneda.{max u v}.map (localPairTransition p D i j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Currying is natural in its test sheaf. -/
private theorem comparison_curry_naturality {K : GrothendieckTopology C}
    {F F' G H : Sheaf K (Type (max u v))} (f : F' ⟶ F) (h : F ⨯ G ⟶ H) :
    f ≫ Sheaf.Hom.curryEquiv F G H h =
      Sheaf.Hom.curryEquiv F' G H (prod.map f (𝟙 G) ≫ h) := by
  change f ≫ (𝟙 F ≫ (Sheaf.Hom.Functor.adjunction G).homEquiv F H
      (((CartesianMonoidalCategory.tensorLeftIsoProd G).app F).hom ≫
        ((prod.braiding F G).inv ≫ h ≫ 𝟙 H) ≫ 𝟙 H) ≫
      (Sheaf.Hom.Functor.ihomIso G H).hom) =
    𝟙 F' ≫ (Sheaf.Hom.Functor.adjunction G).homEquiv F' H
      (((CartesianMonoidalCategory.tensorLeftIsoProd G).app F').hom ≫
        ((prod.braiding F' G).inv ≫ (prod.map f (𝟙 G) ≫ h) ≫ 𝟙 H) ≫ 𝟙 H) ≫
      (Sheaf.Hom.Functor.ihomIso G H).hom
  simp only [Category.id_comp, Category.comp_id]
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left]
  congr 2
  have hn : (MonoidalCategory.tensorLeft G).map f ≫
      ((CartesianMonoidalCategory.tensorLeftIsoProd G).app F).hom =
    ((CartesianMonoidalCategory.tensorLeftIsoProd G).app F').hom ≫ prod.map (𝟙 G) f :=
    (CartesianMonoidalCategory.tensorLeftIsoProd G).hom.naturality f
  rw [← Category.assoc, hn, Category.assoc]
  change _ ≫ prod.map (𝟙 G) f ≫ (prod.braiding F G).inv ≫ h = _
  have hb : prod.map (𝟙 G) f ≫ (prod.braiding F G).inv =
      (prod.braiding F' G).inv ≫ prod.map f (𝟙 G) := by
    exact braid_natural (𝟙 G) f
  simp only [Category.assoc, reassoc_of% hb]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Uncurrying commutes with precomposition on the test sheaf. -/
private theorem comparison_uncurry_naturality {K : GrothendieckTopology C}
    {F F' G H : Sheaf K (Type (max u v))} (f : F' ⟶ F) (h : F ⟶ sheafHom G H) :
    prod.map f (𝟙 G) ≫ (Sheaf.Hom.curryEquiv F G H).symm h =
      (Sheaf.Hom.curryEquiv F' G H).symm (f ≫ h) := by
  apply (Sheaf.Hom.curryEquiv F' G H).injective
  rw [← comparison_curry_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- After Yoneda and product comparison, the local transition still respects overlaps. -/
theorem localPairSheafMap_overlap (D : Over.pseudofunctor.DescentData p) (i j k : I) :
    prod.map ((J.over S).uliftYoneda.map (overlapToLeft p D j k)) (𝟙 _) ≫
        localPairSheafMap J p D i j =
      prod.map ((J.over S).uliftYoneda.map (overlapToRight p D j k)) (𝟙 _) ≫
        localPairSheafMap J p D i k := by
  let Y := (J.over S).uliftYoneda.{max u v}
  have hl := prodComparison_inv_natural Y (overlapToLeft p D j k) (𝟙 (Over.mk (p i)))
  have hr := prodComparison_inv_natural Y (overlapToRight p D j k) (𝟙 (Over.mk (p i)))
  simp only [Functor.map_id, ← PreservesLimitPair.iso_hom, IsIso.Iso.inv_hom] at hl hr
  dsimp only [localPairSheafMap]
  rw [← Category.assoc, ← hl, Category.assoc, ← Y.map_comp,
    ← Category.assoc, ← hr, Category.assoc, ← Y.map_comp]
  congr 1
  apply congrArg Y.map
  have h := localPairTransition_overlap p D i j k
    (Limits.prod (overlapObject p D j k) (Over.mk (p i))) prod.fst prod.snd
  simpa only [← prod.lift_fst_comp_snd_comp, Category.comp_id] using h

/-- Currying the local-pair transition gives a map from each local representable into the
internal Hom from the `i`th covering representable. -/
noncomputable def localToHom
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localSheaf J p D j ⟶
      sheafHom ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i)))
        (localSheaf J p D i) :=
  Sheaf.Hom.curryEquiv (localSheaf J p D j)
    ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i))) (localSheaf J p D i)
      (localPairSheafMap J p D i j)

/-- The local-to-internal-Hom maps respect the overlap relation. -/
theorem localToHom_coequalizes
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    relationFst J p D ≫ Sigma.desc (fun j ↦ localToHom J p D i j) =
      relationSnd J p D ≫ Sigma.desc (fun j ↦ localToHom J p D i j) := by
  apply Sigma.hom_ext
  rintro ⟨j, k⟩
  simp only [relationFst, relationSnd, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
  dsimp only [localToHom]
  rw [comparison_curry_naturality, comparison_curry_naturality]
  exact congrArg (Sheaf.Hom.curryEquiv _ _ _) (localPairSheafMap_overlap J p D i j k)

/-- The descent transitions induce a map from the glued sheaf to the local internal Hom. -/
noncomputable def gluedToHom
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    gluedSheaf J p D ⟶
      sheafHom ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i)))
        (localSheaf J p D i) :=
  coequalizer.desc (Sigma.desc (fun j ↦ localToHom J p D i j))
    (localToHom_coequalizes J p D i)

/-- The forward local comparison evaluates the descent transition on the product of the
covering representable with the glued sheaf. -/
noncomputable def productComparisonHom (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    Limits.prod ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i)))
        (gluedSheaf J p D) ⟶
      (J.over S).uliftYoneda.{max u v}.obj (localObject p D i) :=
  (prod.braiding _ _).hom ≫
    (Sheaf.Hom.curryEquiv (gluedSheaf J p D)
      ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i))) (localSheaf J p D i)).symm
        (gluedToHom J p D i)

/-- The map out of the coequalizer restricts to the specified local-to-Hom map. -/
@[reassoc]
theorem localInclusion_gluedToHom (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localInclusion J p D j ≫ gluedToHom J p D i = localToHom J p D i j := by
  simp [localInclusion, gluedToHom, gluedSheaf, Category.assoc,
    coequalizer.π_desc_assoc, coequalizer.π_desc, Sigma.ι_desc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the forward comparison to a local summand is the descent transition. -/
@[reassoc]
theorem productComparisonHom_local (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    prod.map (𝟙 _) (localInclusion J p D j) ≫ productComparisonHom J p hcover D i =
      (prod.braiding _ _).hom ≫ localPairSheafMap J p D i j := by
  unfold productComparisonHom
  rw [← Category.assoc, braid_natural, Category.assoc,
    comparison_uncurry_naturality, localInclusion_gluedToHom]
  simp only [localToHom, Equiv.symm_apply_apply]

/-- The `i`th local descent object maps canonically to the `i`th covering object. -/
def localObjectToCover (D : Over.pseudofunctor.DescentData p) (i : I) :
    localObject p D i ⟶ Over.mk (p i) :=
  Over.homMk (D.obj i).hom

/-- The inverse local comparison pairs the structural map to the covering representable with
the canonical map into the defining coequalizer. -/
noncomputable def productComparisonInv (D : Over.pseudofunctor.DescentData p) (i : I) :
    (J.over S).uliftYoneda.{max u v}.obj (localObject p D i) ⟶
      Limits.prod ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i)))
        (gluedSheaf J p D) :=
  prod.lift
    ((J.over S).uliftYoneda.{max u v}.map (localObjectToCover p D i))
    (Sigma.ι (localSheaf J p D) i ≫ coequalizer.π (relationFst J p D) (relationSnd J p D))

/-- The first projection of the inverse comparison is the structural map to the cover. -/
@[reassoc]
theorem productComparisonInv_fst (D : Over.pseudofunctor.DescentData p) (i : I) :
    productComparisonInv J p D i ≫ prod.fst =
      (J.over S).uliftYoneda.{max u v}.map (localObjectToCover p D i) := by
  simp [productComparisonInv, prod.lift_fst]

/-- The second projection of the inverse comparison is the local coequalizer inclusion. -/
@[reassoc]
theorem productComparisonInv_snd (D : Over.pseudofunctor.DescentData p) (i : I) :
    productComparisonInv J p D i ≫ prod.snd = localInclusion J p D i := by
  simp [productComparisonInv, localInclusion, prod.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse comparison is natural in the descent datum. -/
@[reassoc]
theorem productComparisonInv_naturality {D E : Over.pseudofunctor.DescentData p}
    (φ : D ⟶ E) (i : I) :
    localMap J p φ i ≫ productComparisonInv J p E i =
      productComparisonInv J p D i ≫ prod.map (𝟙 _) (gluedMap J p φ) := by
  apply prod.hom_ext
  · simp only [Category.assoc, productComparisonInv_fst, prod.map_fst,
      Category.comp_id, ← Functor.map_comp, localMap]
    congr 1
    apply Over.OverMorphism.ext
    exact Over.w (φ.hom i)
  · simp only [Category.assoc, productComparisonInv_snd, prod.map_snd,
      productComparisonInv_snd_assoc, localInclusion_naturality]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The tautological section is unchanged by the local transition to the same member. -/
theorem localPairTransition_self (D : Over.pseudofunctor.DescentData p) (i : I) :
    prod.lift (𝟙 (localObject p D i)) (localObjectToCover p D i) ≫
      localPairTransition p D i i = 𝟙 _ := by
  apply Over.OverMorphism.ext
  have h := localPairTransition_precomp p D i i (localObject p D i)
    (𝟙 _) (localObjectToCover p D i)
  simpa only [Over.id_left, Category.id_comp, localObjectToCover, Over.homMk_left,
    sectionTransport_self] using h

/-- The base map of a local pair to the overlap of its two covering members. -/
def localPairOverlapBaseMap (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (localPair p D i j).left ⟶ overlapBaseObject p j i :=
  pullback.lift (localPairToLocalBase p D i j) (localPairToCover p D i j)
    ((localPairToLocalBase_comp p D i j).trans (localPairToCover_comp p D i j).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The tautological section and its overlap base map define a map over `S`. -/
theorem localPairToOverlap_comm (D : Over.pseudofunctor.DescentData p) (i j : I) :
    pullback.lift (prod.fst : localPair p D i j ⟶ localObject p D j).left
        (localPairOverlapBaseMap p D i j)
        (by rw [localPairOverlapBaseMap, pullback.lift_fst]; all_goals rfl) ≫
        (overlapObject p D j i).hom = (localPair p D i j).hom := by
  dsimp only [overlapObject, Over.map_obj_hom, Over.pullback_obj_hom, overlapToBase]
  erw [pullback.lift_snd_assoc]
  erw [localPairOverlapBaseMap, pullback.lift_fst_assoc]
  exact localPairToLocalBase_comp p D i j

/-- A local pair maps to the overlap which relates its section to the transported section. -/
def localPairToOverlap (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPair p D i j ⟶ overlapObject p D j i :=
  Over.homMk (pullback.lift
    (prod.fst : localPair p D i j ⟶ localObject p D j).left
    (localPairOverlapBaseMap p D i j)
    (by rw [localPairOverlapBaseMap, pullback.lift_fst]; all_goals rfl))
    (localPairToOverlap_comm p D i j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The left projection of the local-pair overlap map recovers its original section. -/
@[reassoc]
theorem localPairToOverlap_toLeft (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairToOverlap p D i j ≫ overlapToLeft p D j i = prod.fst := by
  apply Over.OverMorphism.ext
  simp [localPairToOverlap, overlapToLeft, pullback.lift_fst]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The right section of the local-pair overlap map lies over its specified cover map. -/
theorem localPairToOverlap_rightBase (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (localPairToOverlap p D i j ≫ overlapToRight p D j i).left ≫ (D.obj i).hom =
      localPairToCover p D i j := by
  let φ := D.hom (overlapToBase p j i) (pullback.fst (p j) (p i))
    (pullback.snd (p j) (p i)) (overlap_fst_comp p j i) (overlap_snd_comp p j i)
  have hw := Over.w φ
  change φ.left ≫ pullback.snd (D.obj i).hom (pullback.snd (p j) (p i)) =
    pullback.snd (D.obj j).hom (pullback.fst (p j) (p i)) at hw
  have hc := congrArg (fun f => (localPairToOverlap p D i j).left ≫ φ.left ≫ f)
    (pullback.condition (f := (D.obj i).hom) (g := pullback.snd (p j) (p i)))
  have hw' := congrArg
    (fun f => (localPairToOverlap p D i j).left ≫ f ≫ pullback.snd (p j) (p i)) hw
  have h := hc.trans (by simpa only [Category.assoc] using hw')
  simpa only [Over.comp_left, overlapToRight, Over.homMk_left, Category.assoc,
    localPairToOverlap, pullback.lift_snd_assoc, localPairOverlapBaseMap,
    pullback.lift_snd] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The right projection of the local-pair overlap map is precisely the transported section. -/
@[reassoc]
theorem localPairToOverlap_toRight (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairToOverlap p D i j ≫ overlapToRight p D j i = localPairTransition p D i j := by
  apply Over.OverMorphism.ext
  have h := overlap_sectionTransport p D j i (localPair p D i j)
    (localPairToOverlap p D i j)
  simp only [localPairToOverlap_toLeft, localPairToOverlap_rightBase] at h
  change _ = localPairToDescentObject p D i j
  rw [localPairToDescentObject_eq]
  exact h.symm

/-- The overlap relation identifies a section with its transported section in the glued sheaf. -/
@[reassoc]
theorem localPairTransition_localInclusion (D : Over.pseudofunctor.DescentData p) (i j : I) :
    (J.over S).uliftYoneda.map (localPairTransition p D i j) ≫ localInclusion J p D i =
      (J.over S).uliftYoneda.map (prod.fst : localPair p D i j ⟶ localObject p D j) ≫
        localInclusion J p D j := by
  have h := congrArg (fun f => (J.over S).uliftYoneda.map (localPairToOverlap p D i j) ≫ f)
    (overlap_localInclusion J p D j i)
  simpa only [← Functor.map_comp_assoc, localPairToOverlap_toLeft,
    localPairToOverlap_toRight] using h.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The local transition preserves its specified covering projection. -/
@[reassoc]
theorem localPairTransition_toCover (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairTransition p D i j ≫ localObjectToCover p D i = prod.snd := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, localPairTransition, localObjectToCover, Over.homMk_left,
    localPairToDescentObject_eq, sectionTransport_comm]

/-- Evaluation of a local transition followed by its covering projection is the second
projection of the sheaf product. -/
@[reassoc]
theorem localPairSheafMap_toCover (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairSheafMap J p D i j ≫ (J.over S).uliftYoneda.map (localObjectToCover p D i) =
      prod.snd := by
  rw [localPairSheafMap, Category.assoc, ← Functor.map_comp, localPairTransition_toCover]
  exact PreservesLimitPair.iso_inv_snd _ _ _

/-- Evaluation of a local transition preserves its image in the glued sheaf. -/
@[reassoc]
theorem localPairSheafMap_localInclusion (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairSheafMap J p D i j ≫ localInclusion J p D i =
      prod.fst ≫ localInclusion J p D j := by
  rw [localPairSheafMap, Category.assoc, localPairTransition_localInclusion,
    ← Category.assoc, PreservesLimitPair.iso_inv_fst]

/-- Evaluating a local transition and pairing its covering map and glued image recovers the
original local pair. -/
theorem localPairSheafMap_productComparisonInv
    (D : Over.pseudofunctor.DescentData p) (i j : I) :
    localPairSheafMap J p D i j ≫ productComparisonInv J p D i =
      (prod.braiding _ _).hom ≫ prod.map (𝟙 _) (localInclusion J p D j) := by
  apply prod.hom_ext
  · simp [Category.assoc, productComparisonInv_fst, localPairSheafMap_toCover, prod.braiding, prod.lift_fst, prod.lift_snd]
  · simp [Category.assoc, productComparisonInv_snd, localPairSheafMap_localInclusion,
      prod.braiding, prod.lift_fst, prod.lift_snd]

/-- The forward and inverse local comparison maps compose to the identity on the product. -/
theorem productComparison_hom_inv_id (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    productComparisonHom J p hcover D i ≫ productComparisonInv J p D i = 𝟙 _ := by
  apply (cancel_epi (prod.braiding (gluedSheaf J p D)
    ((J.over S).uliftYoneda.obj (Over.mk (p i)))).hom).mp
  apply (Sheaf.Hom.curryEquiv _ _ _).injective
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro j
  change localInclusion J p D j ≫ Sheaf.Hom.curryEquiv _ _ _ _ =
    localInclusion J p D j ≫ Sheaf.Hom.curryEquiv _ _ _ _
  rw [comparison_curry_naturality, comparison_curry_naturality]
  congr 1
  simp only [Category.comp_id]
  rw [← Category.assoc, braid_natural, Category.assoc,
    productComparisonHom_local_assoc, prod.symmetry_assoc,
    localPairSheafMap_productComparisonInv]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse and forward local comparison maps compose to the identity on the local
representable. -/
theorem productComparison_inv_hom_id (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    productComparisonInv J p D i ≫ productComparisonHom J p hcover D i = 𝟙 _ := by
  let Y := (J.over S).uliftYoneda.{max u v}
  have hfactor : productComparisonInv J p D i =
      prod.lift (Y.map (localObjectToCover p D i)) (𝟙 _) ≫
        prod.map (𝟙 _) (localInclusion J p D i) := by
    apply prod.hom_ext <;>
      simp [Y, productComparisonInv, localInclusion, Category.assoc, prod.lift_fst, prod.lift_snd]
  have hswap : prod.lift (Y.map (localObjectToCover p D i)) (𝟙 _) ≫
      (prod.braiding _ _).hom =
        prod.lift (𝟙 _) (Y.map (localObjectToCover p D i)) := by
    apply prod.hom_ext <;> simp [prod.braiding, Category.assoc, prod.lift_fst, prod.lift_snd]
  have hprod : Y.map (prod.lift (𝟙 _) (localObjectToCover p D i)) ≫
      (PreservesLimitPair.iso Y (localObject p D i) (Over.mk (p i))).hom =
        prod.lift (𝟙 _) (Y.map (localObjectToCover p D i)) := by
    apply prod.hom_ext <;>
      simp [PreservesLimitPair.iso_hom, prodComparison, ← Functor.map_comp, prod.lift_fst, prod.lift_snd]
  rw [hfactor, Category.assoc, productComparisonHom_local, ← Category.assoc,
    hswap, localPairSheafMap, ← hprod, Category.assoc, Iso.hom_inv_id_assoc,
    ← Y.map_comp, localPairTransition_self, Y.map_id]

/-- On each covering member, the product of the glued sheaf with its representable is
isomorphic to the representable sheaf of the corresponding local object. -/
noncomputable def productIso (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    Limits.prod ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i)))
        (gluedSheaf J p D) ≅
      (J.over S).uliftYoneda.{max u v}.obj (localObject p D i) where
  hom := productComparisonHom J p hcover D i
  inv := productComparisonInv J p D i
  hom_inv_id := productComparison_hom_inv_id J p hcover D i
  inv_hom_id := productComparison_inv_hom_id J p hcover D i

/-- The forward map of `productIso` is the explicit descent comparison. -/
theorem productIso_hom (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    (productIso J p hcover D i).hom = productComparisonHom J p hcover D i := rfl

/-- The inverse map of `productIso` is the local inclusion into the glued coequalizer. -/
theorem productIso_inv (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) (i : I) :
    (productIso J p hcover D i).inv = productComparisonInv J p D i := rfl

/-- The glued sheaf is locally representable along the covering family. -/
theorem gluedSheaf_locallyRepresentable
    (hcover : Sieve.ofArrows X p ∈ J S) (D : Over.pseudofunctor.DescentData p) :
    locallyRepresentableAlong J p (gluedSheaf J p D) := by
  intro i
  exact ⟨localObject p D i, ⟨(productIso J p hcover D i).symm⟩⟩

/-- Explicit representable descent glues slice-object descent data to locally representable
sheaves on the slice site. -/
def glue (hcover : Sieve.ofArrows X p ∈ J S) :
    Over.pseudofunctor.DescentData p ⥤ LocallyRepresentableAlong J p where
  obj D := ⟨gluedSheaf J p D, gluedSheaf_locallyRepresentable J p hcover D⟩
  map φ := ObjectProperty.homMk (gluedMap J p φ)
  map_id D := congrArg ObjectProperty.homMk (gluedMap_id J p D)
  map_comp φ ψ := congrArg ObjectProperty.homMk (gluedMap_comp J p φ ψ)

/-- Representable gluing is an equivalence for a covering family. -/
instance glueIsEquivalence (hcover : Sieve.ofArrows X p ∈ J S) :
    Functor.IsEquivalence (glue J p hcover) := sorry

/-- The specified forward comparison is natural in the descent datum. -/
@[reassoc]
theorem productComparisonHom_naturality (hcover : Sieve.ofArrows X p ∈ J S)
    {D E : Over.pseudofunctor.DescentData p} (φ : D ⟶ E) (i : I) :
    prod.map (𝟙 _) (gluedMap J p φ) ≫ productComparisonHom J p hcover E i =
      productComparisonHom J p hcover D i ≫ localMap J p φ i := by
  apply (cancel_mono (productIso J p hcover E i).inv).mp
  change _ ≫ productComparisonInv J p E i = _ ≫ productComparisonInv J p E i
  rw [Category.assoc, productComparison_hom_inv_id, Category.comp_id,
    Category.assoc, productComparisonInv_naturality,
    ← Category.assoc, productComparison_hom_inv_id, Category.id_comp]

/-- The sheaf glued from descent data is representable exactly when that descent datum is
effective. -/
theorem representable_iff_effective (hcover : Sieve.ofArrows X p ∈ J S)
    (D : Over.pseudofunctor.DescentData p) :
    ((J.over S).uliftYoneda.{max u v}).essImage ((glue J p hcover).obj D).obj ↔
      Over.DescentData.IsEffective X p D := sorry

end CategoryTheory.GrothendieckTopology.RepresentableDescent
