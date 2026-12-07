module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration.Small

/-!
# Finite-Type Sheaves of Modules

This file owns closure properties of Mathlib's
`SheafOfModules.IsFiniteType` predicate.  The statements live over an
arbitrary sheaf of rings on a site; ringed-space formulations are obtained by
specialization.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v u'

namespace SheafOfModules

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

section Free

variable [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A free module sheaf on a finite indexing type
is of finite type. -/
@[stacks 01BP "finite free module sheaves"]
instance free_isFiniteType (I : Type u) [Finite I] :
    (free (R := R) I).IsFiniteType := sorry

end Free

section Isomorphisms

variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The object property of finite-type `R`-module sheaves is invariant under isomorphism. -/
instance isFiniteType_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms
      (IsFiniteType : ObjectProperty (SheafOfModules.{u} R)) := sorry

/-- Transporting a finite-type `R`-module sheaf across an isomorphism preserves finite type. -/
theorem isFiniteType_of_iso
    {M N : SheafOfModules.{u} R} (e : M ≅ N) [M.IsFiniteType] :
    N.IsFiniteType := sorry

end Isomorphisms

section Quotients

variable [HasSheafify J AddCommGrpCat.{u}]
  [HasSheafify J (Type u)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

/-- A quotient of a finite-type sheaf of `R`-modules is finite type. -/
theorem isFiniteType_of_epi
    {M N : SheafOfModules.{u} R} (p : M ⟶ N) [Epi p] [M.IsFiniteType] :
    N.IsFiniteType := sorry

/-- The finite-type module-sheaf property is closed under quotients. -/
instance isFiniteType_isClosedUnderQuotients :
    ObjectProperty.IsClosedUnderQuotients
      (IsFiniteType : ObjectProperty (SheafOfModules.{u} R)) := sorry

/-- The cokernel of a map into a finite-type sheaf of `R`-modules is finite type. -/
theorem isFiniteType_cokernel
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) [N.IsFiniteType] :
    (cokernel f).IsFiniteType := sorry

/-- The coimage of a map from a finite-type sheaf of `R`-modules is finite type. -/
theorem isFiniteType_coimage
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) [M.IsFiniteType] :
    (Abelian.coimage f).IsFiniteType := sorry

/-- The image of a map from a finite-type sheaf of `R`-modules is
finite type. -/
@[stacks 01B7 "(1)"]
theorem isFiniteType_image
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) [M.IsFiniteType] :
    (Abelian.image f).IsFiniteType := sorry

end Quotients

section Extensions

variable [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

/-- The finite-type module-sheaf property is closed under short exact extensions. -/
instance isFiniteType_isClosedUnderExtensions :
    ObjectProperty.IsClosedUnderExtensions
      (IsFiniteType : ObjectProperty (SheafOfModules.{u} R)) := sorry

/-- In a short exact complex of `R`-module sheaves, finite type of the
outer terms implies finite type of the middle term. -/
@[stacks 01B7 "(2)"]
theorem isFiniteType_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
    [S.X₁.IsFiniteType] [S.X₃.IsFiniteType] :
    S.X₂.IsFiniteType := sorry

end Extensions

section FiniteGenerators

variable [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Replace a finite family of generators by a finite free epimorphism with a
natural-number rank. The reindexing uses an equivalence of the given finite
indexing type, rather than selecting a module-sheaf representative. -/
theorem GeneratingSections.exists_finiteFree_epi {M : SheafOfModules.{u} R}
    (G : M.GeneratingSections)
    [G.IsFiniteType] :
    ∃ (n : ℕ) (p : free (R := R) (ULift.{u} (Fin n)) ⟶ M), Epi p := by
  classical
  letI := Fintype.ofFinite G.I
  let e : ULift.{u} (Fin (Fintype.card G.I)) ≃ G.I :=
    Equiv.ulift.trans (Fintype.equivFin G.I).symm
  let e' := (freeFunctor (R := R)).mapIso e.toIso
  letI : IsIso e'.hom := e'.isIso_hom
  exact ⟨Fintype.card G.I, e'.hom ≫ G.π,
    epi_comp' (inferInstance : Epi e'.hom) G.epi⟩

end FiniteGenerators

section Representatives

variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A cover labelled by site objects and natural-number ranks. Repeated copies
of an object with the same rank do not enlarge the indexing type. -/
structure FiniteTypePresentationCover (J : GrothendieckTopology C) where
  charts : Set (C × ℕ)
  coversTop : J.CoversTop (fun i : charts ↦ i.1.1)

namespace FiniteTypePresentationCover

variable (A : FiniteTypePresentationCover J)

/-- The prescribed finite free module sheaf on a chart. -/
def freeOn (i : A.charts) : SheafOfModules.{u} (R.over i.1.1) :=
  free (ULift.{u} (Fin i.1.2))

/-- Sections of a chart's finite free module sheaf on an object above the chart. -/
abbrev Sections (i : A.charts) {Y : C} (f : Y ⟶ i.1.1) :=
  (A.freeOn (R := R) i).val.obj (Opposite.op (Over.mk f))

/-- Restriction of a local finite free section along an arbitrary site arrow. -/
def restrict (i : A.charts) {Y Z : C} (f : Y ⟶ i.1.1) (h : Z ⟶ Y)
    (a : A.Sections (R := R) i f) : A.Sections (R := R) i (h ≫ f) :=
  (A.freeOn (R := R) i).val.map
    (Over.homMk (U := Over.mk (h ≫ f)) (V := Over.mk f) h rfl).op a

end FiniteTypePresentationCover

/-- Bounded overlap data for local finite free presentations. Relations are
recorded on every pair of arrows with common source, so no pullbacks in the
site are required. The diagonal relations also record the local kernels.

This type is in `Type (max u v u')`: it contains subsets of a fixed small
family of section types, and contains neither module-sheaf objects nor
arbitrary types of generators as fields. -/
structure FiniteTypeOverlapCode (R : Sheaf J RingCat.{u}) where
  cover : FiniteTypePresentationCover J
  relation (i j : cover.charts) {Y : C} (f : Y ⟶ i.1.1) (g : Y ⟶ j.1.1) :
    Set (cover.Sections (R := R) i f × cover.Sections (R := R) j g)
  restriction (i j : cover.charts) {Y Z : C} (f : Y ⟶ i.1.1) (g : Y ⟶ j.1.1)
      (h : Z ⟶ Y) (a : cover.Sections (R := R) i f)
      (b : cover.Sections (R := R) j g) :
    (a, b) ∈ relation i j f g →
      (cover.restrict i f h a, cover.restrict j g h b) ∈
        relation i j (h ≫ f) (h ≫ g)

namespace FiniteTypeOverlapCode

variable (A : FiniteTypePresentationCover J) (M : SheafOfModules.{u} R)
  (p : ∀ i : A.charts, A.freeOn (R := R) i ⟶ M.over i.1.1)

/-- Record equality of the images of local free sections in a specified sheaf.
All data fields are given by formulas; no representative sheaf is selected. -/
def ofFamily : FiniteTypeOverlapCode R where
  cover := A
  relation i j {Y} f g :=
    {ab | (p i).val.app (Opposite.op (Over.mk f)) ab.1 =
      (p j).val.app (Opposite.op (Over.mk g)) ab.2}
  restriction i j {Y Z} f g h a b hab := by
    change (p i).val.app (Opposite.op (Over.mk (h ≫ f))) ((A.freeOn i).val.map
        (Over.homMk (U := Over.mk (h ≫ f)) (V := Over.mk f) h rfl).op a) =
      (p j).val.app (Opposite.op (Over.mk (h ≫ g))) ((A.freeOn j).val.map
        (Over.homMk (U := Over.mk (h ≫ g)) (V := Over.mk g) h rfl).op b)
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
    exact congrArg (M.val.map h.op) hab

@[simp]
theorem ofFamily_relation (i j : A.charts) {Y : C}
    (f : Y ⟶ i.1.1) (g : Y ⟶ j.1.1)
    (a : A.Sections (R := R) i f) (b : A.Sections (R := R) j g) :
    (a, b) ∈ (ofFamily A M p).relation i j f g ↔
      (p i).val.app (Opposite.op (Over.mk f)) a =
        (p j).val.app (Opposite.op (Over.mk g)) b := Iff.rfl

/-- The diagonal overlap relation with zero recovers the actual local kernel. -/
theorem ofFamily_relation_zero (i : A.charts) {Y : C} (f : Y ⟶ i.1.1)
    (a : A.Sections (R := R) i f) :
    (a, 0) ∈ (ofFamily A M p).relation i i f f ↔
      a ∈ LinearMap.ker ((p i).val.app (Opposite.op (Over.mk f))).hom := by
  change (((p i).val.app (Opposite.op (Over.mk f))).hom a =
    ((p i).val.app (Opposite.op (Over.mk f))).hom 0) ↔ _
  simp only [map_zero, LinearMap.mem_ker]

/-- A code is represented by local finite free epimorphisms if its overlap
relations are exactly equality of their images. This is a proposition about
the code, not an extra field containing a realization. -/
def Presents (D : FiniteTypeOverlapCode R) (M : SheafOfModules.{u} R) : Prop :=
  ∃ p : ∀ i : D.cover.charts, D.cover.freeOn (R := R) i ⟶ M.over i.1.1,
    (∀ i, Epi (p i)) ∧ D = ofFamily D.cover M p

theorem ofFamily_presents (hp : ∀ i, Epi (p i)) :
    (ofFamily A M p).Presents M :=
  ⟨p, hp, rfl⟩

variable {M} in
/-- A representation by the local finite free maps of a code implies finite
type, using the code's specified covering family. -/
theorem Presents.isFiniteType {D : FiniteTypeOverlapCode R} (h : D.Presents M) :
    M.IsFiniteType := by
  obtain ⟨p, hp, _⟩ := h
  let q : M.LocalGeneratorsData.{u'} :=
    { I := D.cover.charts
      X := fun i ↦ i.1.1
      coversTop := D.cover.coversTop
      generators i :=
        { I := ULift.{u} (Fin i.1.2)
          s := (M.over i.1.1).freeHomEquiv (p i)
          epi := by
            simpa only [Equiv.symm_apply_apply, FiniteTypePresentationCover.freeOn]
              using hp i } }
  refine ⟨⟨q, ⟨fun i ↦ ?_⟩⟩⟩
  exact ⟨inferInstanceAs (Finite (ULift.{u} (Fin i.1.2)))⟩


/-- Equality of codes identifies all local equalities, including diagonal kernels. -/
theorem ofFamily_eq_iff {N : SheafOfModules.{u} R}
    (q : ∀ i : A.charts, A.freeOn (R := R) i ⟶ N.over i.1.1)
    (h : ofFamily A M p = ofFamily A N q)
    (i j : A.charts) {Y : C} (f : Y ⟶ i.1.1) (g : Y ⟶ j.1.1)
    (a : A.Sections (R := R) i f) (b : A.Sections (R := R) j g) :
    (p i).val.app (Opposite.op (Over.mk f)) a =
        (p j).val.app (Opposite.op (Over.mk g)) b ↔
      (q i).val.app (Opposite.op (Over.mk f)) a =
        (q j).val.app (Opposite.op (Over.mk g)) b := by
  change (a, b) ∈ (ofFamily A M p).relation i j f g ↔
    (a, b) ∈ (ofFamily A N q).relation i j f g
  have hrel : (ofFamily A M p).relation = (ofFamily A N q).relation := by
    injection h
  exact Iff.of_eq (congrArg (fun r ↦ (a, b) ∈ r i j f g) hrel)

set_option backward.isDefEq.respectTransparency false in
/-- A map is determined by its composites with the prescribed local epimorphisms.
This uses only the covering condition and the sheaf's separatedness. -/
theorem hom_ext {N : SheafOfModules.{u} R} (hp : ∀ i, Epi (p i))
    {f g : M ⟶ N} (h : ∀ i, p i ≫ f.over i.1.1 = p i ≫ g.over i.1.1) :
    f = g := by
  have hi (i : A.charts) : f.over i.1.1 = g.over i.1.1 := by
    letI := hp i
    exact (cancel_epi (p i)).mp (h i)
  apply (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map_injective
  apply NatTrans.ext
  funext X
  apply N.isSheaf.hom_ext (A.coversTop.cover X.unop)
  rintro ⟨Y, a, ⟨i, ⟨b⟩⟩⟩
  change ((PresheafOfModules.toPresheaf R.obj).map f.val).app X ≫
      N.val.presheaf.map a.op =
    ((PresheafOfModules.toPresheaf R.obj).map g.val).app X ≫
      N.val.presheaf.map a.op
  have hy : f.val.app (Opposite.op Y) = g.val.app (Opposite.op Y) :=
    congrArg (fun k : M.over i.1.1 ⟶ N.over i.1.1 ↦
      k.val.app (Opposite.op (Over.mk b))) (hi i)
  calc
    _ = M.val.presheaf.map a.op ≫
        ((PresheafOfModules.toPresheaf R.obj).map f.val).app (Opposite.op Y) :=
      (((PresheafOfModules.toPresheaf R.obj).map f.val).naturality a.op).symm
    _ = M.val.presheaf.map a.op ≫
        ((PresheafOfModules.toPresheaf R.obj).map g.val).app (Opposite.op Y) :=
      congrArg (fun k : M.val.obj (Opposite.op Y) ⟶ N.val.obj (Opposite.op Y) ↦
        M.val.presheaf.map a.op ≫ AddCommGrpCat.ofHom k.hom.toAddMonoidHom) hy
    _ = ((PresheafOfModules.toPresheaf R.obj).map g.val).app X ≫
        N.val.presheaf.map a.op :=
      ((PresheafOfModules.toPresheaf R.obj).map g.val).naturality a.op

section Comparison

variable [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (N : SheafOfModules.{u} R)
  (q : ∀ i : A.charts, A.freeOn (R := R) i ⟶ N.over i.1.1)

/-- The explicit product presheaf in which the local graph sections live. -/
def pairPresheaf : PresheafOfModules.{u} R.obj where
  obj X := ModuleCat.of (R.obj.obj X) (M.val.obj X × N.val.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := ModuleCat.of (R.obj.obj X) (M.val.obj X × N.val.obj X))
    (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
      (ModuleCat.of (R.obj.obj Y) (M.val.obj Y × N.val.obj Y)))
    { toFun x := (M.val.map f x.1, N.val.map f x.2)
      map_add' x y := Prod.ext (map_add (M.val.map f).hom x.1 y.1)
        (map_add (N.val.map f).hom x.2 y.2)
      map_smul' r x := by
        exact Prod.ext (M.val.map_smul f r x.1) (N.val.map_smul f r x.2) }
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (M.val.map (𝟙 X) x.1, N.val.map (𝟙 X) x.2) = x
    ext <;> simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (M.val.map_comp_apply f g x.1) (N.val.map_comp_apply f g x.2)

/-- The presheaf generated by all paired images of the same local free section.
The span is taken inside a fixed product module, so its universe stays `u`. -/
def graphSubmodule : (pairPresheaf M N).Submodule where
  obj X := Submodule.span (R.obj.obj X)
    {x | ∃ (i : A.charts) (f : X.unop ⟶ i.1.1)
      (a : A.Sections (R := R) i f),
      x = ((p i).val.app (Opposite.op (Over.mk f)) a,
        (q i).val.app (Opposite.op (Over.mk f)) a)}
  map {X Y} f := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, g, a, rfl⟩
    apply Submodule.subset_span
    refine ⟨i, f.unop ≫ g, A.restrict i g f.unop a, ?_⟩
    exact Prod.ext
      (PresheafOfModules.naturality_apply (p i).val
        (Over.homMk (U := Over.mk (f.unop ≫ g)) (V := Over.mk g) f.unop rfl).op a).symm
      (PresheafOfModules.naturality_apply (q i).val
        (Over.homMk (U := Over.mk (f.unop ≫ g)) (V := Over.mk g) f.unop rfl).op a).symm

/-- The graph before sheafification, with no chosen representative or isomorphism. -/
abbrev graphPresheaf : PresheafOfModules.{u} R.obj :=
  (graphSubmodule A M p N q).toPresheafOfModules


/-- The first projection of the explicit graph presheaf. -/
def graphFst : graphPresheaf A M p N q ⟶ M.val where
  app X := ModuleCat.ofHom
    ((LinearMap.fst (R.obj.obj X) (M.val.obj X) (N.val.obj X)).comp
      ((graphSubmodule A M p N q).obj X).subtype)
  naturality f := by ext x; rfl

/-- The second projection of the explicit graph presheaf. -/
def graphSnd : graphPresheaf A M p N q ⟶ N.val where
  app X := ModuleCat.ofHom
    ((LinearMap.snd (R.obj.obj X) (M.val.obj X) (N.val.obj X)).comp
      ((graphSubmodule A M p N q).obj X).subtype)
  naturality f := by ext x; rfl

/-- Sheafification supplies the canonical gluing of the local graph sections. -/
def graphSheaf : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj (graphPresheaf A M p N q)

/-- The specified first projection after gluing. -/
def graphSheafFst : graphSheaf A M p N q ⟶ M :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).symm (graphFst A M p N q)

/-- The specified second projection after gluing. -/
def graphSheafSnd : graphSheaf A M p N q ⟶ N :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).symm (graphSnd A M p N q)

/-- Inclusion of a chart's paired free sections into the graph presheaf. -/
def graphLocalLift₀ (i : A.charts) :
    (A.freeOn (R := R) i).val ⟶
      (PresheafOfModules.pushforward (F := Over.forget i.1.1)
        (𝟙 (R.over i.1.1).obj)).obj (graphPresheaf A M p N q) where
  app X := ModuleCat.ofHom
    (X := (A.freeOn (R := R) i).val.obj X)
    (Y := ((PresheafOfModules.pushforward (F := Over.forget i.1.1)
      (𝟙 (R.over i.1.1).obj)).obj (graphPresheaf A M p N q)).obj X)
    { toFun a := ⟨((p i).val.app X a, (q i).val.app X a),
        Submodule.subset_span ⟨i, X.unop.hom, a, rfl⟩⟩
      map_add' a b := by
        apply Subtype.ext
        exact Prod.ext (map_add ((p i).val.app X).hom a b)
          (map_add ((q i).val.app X).hom a b)
      map_smul' r a := by
        apply Subtype.ext
        exact Prod.ext (map_smul ((p i).val.app X).hom r a)
          (map_smul ((q i).val.app X).hom r a) }
  naturality f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact Prod.ext
      (PresheafOfModules.naturality_apply (p i).val f a)
      (PresheafOfModules.naturality_apply (q i).val f a)

/-- The same local inclusion after canonical sheafification. -/
def graphLocalLift (i : A.charts) :
    A.freeOn (R := R) i ⟶ (graphSheaf A M p N q).over i.1.1 :=
  ⟨graphLocalLift₀ A M p N q i ≫
    (PresheafOfModules.pushforward (F := Over.forget i.1.1)
      (𝟙 (R.over i.1.1).obj)).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
          (graphPresheaf A M p N q))⟩

theorem graph_unit_fst :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        (graphPresheaf A M p N q) ≫ (graphSheafFst A M p N q).val =
      graphFst A M p N q := by
  exact (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).apply_symm_apply _

theorem graph_unit_snd :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        (graphPresheaf A M p N q) ≫ (graphSheafSnd A M p N q).val =
      graphSnd A M p N q := by
  exact (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).apply_symm_apply _

@[reassoc (attr := simp)]
theorem graphLocalLift_fst (i : A.charts) :
    graphLocalLift A M p N q i ≫ (graphSheafFst A M p N q).over i.1.1 = p i := by
  ext X a
  exact ConcreteCategory.congr_hom
    (congrArg (fun k ↦ k.app (Opposite.op X.unop.left))
      (graph_unit_fst A M p N q))
    ⟨((p i).val.app X a, (q i).val.app X a),
      Submodule.subset_span ⟨i, X.unop.hom, a, rfl⟩⟩

@[reassoc (attr := simp)]
theorem graphLocalLift_snd (i : A.charts) :
    graphLocalLift A M p N q i ≫ (graphSheafSnd A M p N q).over i.1.1 = q i := by
  ext X a
  exact ConcreteCategory.congr_hom
    (congrArg (fun k ↦ k.app (Opposite.op X.unop.left))
      (graph_unit_snd A M p N q))
    ⟨((p i).val.app X a, (q i).val.app X a),
      Submodule.subset_span ⟨i, X.unop.hom, a, rfl⟩⟩

/-- The first graph projection is an epimorphism whenever the displayed local
presentations of its first realization are epimorphisms. No overlap equality
or epimorphism assumption on the second family is needed for this direction. -/
theorem graphSheafFst_epi (hp : ∀ i, Epi (p i)) :
    Epi (graphSheafFst A M p N q) := by
  constructor
  intro Z f g hfg
  apply hom_ext A M p hp
  intro i
  calc
    p i ≫ f.over i.1.1 =
        graphLocalLift A M p N q i ≫
          (overFunctor R i.1.1).map (graphSheafFst A M p N q ≫ f) := by
      rw [Functor.map_comp, ← Category.assoc, graphLocalLift_fst]
    _ = graphLocalLift A M p N q i ≫
          (overFunctor R i.1.1).map (graphSheafFst A M p N q ≫ g) := by
      rw [hfg]
    _ = p i ≫ g.over i.1.1 := by
      rw [Functor.map_comp, ← Category.assoc, graphLocalLift_fst]

/-- The same-code graph projects isomorphically to its first realization.
Epimorphy is proved in `graphSheafFst_epi`. The remaining descent step uses
the overlap relations to prove local injectivity. -/
theorem graphSheafFst_isIso (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) :
    IsIso (graphSheafFst A M p N q) := by
  sorry

/-- The specified comparison: invert the first graph projection and then take
its second projection. The only inverse is that of this named canonical map. -/
def comparisonHom (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) : M ⟶ N := by
  letI := graphSheafFst_isIso A M p N q hp hq h
  exact inv (graphSheafFst A M p N q) ≫ graphSheafSnd A M p N q

@[reassoc (attr := simp)]
theorem comparisonHom_compatible (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) (i : A.charts) :
    p i ≫ (comparisonHom A M p N q hp hq h).over i.1.1 = q i := by
  letI := graphSheafFst_isIso A M p N q hp hq h
  change p i ≫ (overFunctor R i.1.1).map
    (inv (graphSheafFst A M p N q) ≫ graphSheafSnd A M p N q) = q i
  rw [Functor.map_comp, ← graphLocalLift_fst A M p N q i]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact graphLocalLift_snd A M p N q i

/-- The comparison is independent of all representatives of local free sections:
any morphism with the stated chart formulas is this comparison. -/
theorem comparisonHom_unique (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) (f : M ⟶ N)
    (hf : ∀ i, p i ≫ f.over i.1.1 = q i) :
    f = comparisonHom A M p N q hp hq h := by
  apply hom_ext A M p hp
  intro i
  rw [hf, comparisonHom_compatible]

theorem comparisonHom_comp (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) :
    comparisonHom A M p N q hp hq h ≫ comparisonHom A N q M p hq hp h.symm = 𝟙 M := by
  apply hom_ext A M p hp
  intro i
  change p i ≫ (overFunctor R i.1.1).map (_ ≫ _) = _
  rw [Functor.map_comp, ← Category.assoc, comparisonHom_compatible,
    comparisonHom_compatible]
  simp

/-- The unique isomorphism compatible with the two specified local presentations.
Both maps are supplied by the same explicit graph construction, in opposite orders. -/
def comparisonIso (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) : M ≅ N where
  hom := comparisonHom A M p N q hp hq h
  inv := comparisonHom A N q M p hq hp h.symm
  hom_inv_id := comparisonHom_comp A M p N q hp hq h
  inv_hom_id := comparisonHom_comp A N q M p hq hp h.symm

/-- Uniqueness is relative to the displayed epimorphisms, rather than to the
existential witnesses hidden by `Presents`. -/
theorem existsUnique_compatible_iso (hp : ∀ i, Epi (p i)) (hq : ∀ i, Epi (q i))
    (h : ofFamily A M p = ofFamily A N q) :
    ∃! e : M ≅ N, ∀ i, p i ≫ e.hom.over i.1.1 = q i := by
  refine ⟨comparisonIso A M p N q hp hq h, comparisonHom_compatible A M p N q hp hq h, ?_⟩
  intro e he
  apply Iso.ext
  exact comparisonHom_unique A M p N q hp hq h e.hom he

variable {M N} in
/-- Same-code presentations give isomorphic module sheaves. No witness is
extracted from `Presents` to define data: elimination occurs only in this proof. -/
theorem Presents.nonempty_iso {D : FiniteTypeOverlapCode R}
    (hM : D.Presents M) (hN : D.Presents N) : Nonempty (M ≅ N) := by
  obtain ⟨p, hp, hMp⟩ := hM
  obtain ⟨q, hq, hNq⟩ := hN
  exact ⟨comparisonIso D.cover M p N q hp hq (hMp.symm.trans hNq)⟩

end Comparison

end FiniteTypeOverlapCode

/-- Every finite-type module sheaf gives bounded overlap data. The cover
contains precisely the object/rank pairs admitting a finite free epimorphism.
Choice is used only in this existence proof to select such epimorphisms;
their existence follows from the given finite generators. -/
theorem exists_finiteTypeOverlapCode (M : SheafOfModules.{u} R) [M.IsFiniteType] :
    ∃ D : FiniteTypeOverlapCode R, D.Presents M := by
  classical
  let charts : Set (C × ℕ) := {i | ∃ p :
    free (R := R.over i.1) (ULift.{u} (Fin i.2)) ⟶ M.over i.1, Epi p}
  have hcover : J.CoversTop (fun i : charts ↦ i.1.1) := by
    obtain ⟨q, hq⟩ := IsFiniteType.exists_localGeneratorsData M
    intro Y
    apply J.superset_covering _ (q.coversTop Y)
    intro Z f hf
    obtain ⟨i, ⟨g⟩⟩ := hf
    letI := hq.isFiniteType i
    obtain ⟨n, p, hp⟩ := (q.generators i).exists_finiteFree_epi
    exact ⟨⟨(q.X i, n), ⟨p, hp⟩⟩, ⟨g⟩⟩
  let A : FiniteTypePresentationCover J := ⟨charts, hcover⟩
  have hp : ∀ i : A.charts, ∃ p : A.freeOn (R := R) i ⟶ M.over i.1.1, Epi p :=
    fun i ↦ i.2
  choose p hp using hp
  exact ⟨FiniteTypeOverlapCode.ofFamily A M p,
    FiniteTypeOverlapCode.ofFamily_presents A M p hp⟩

/-- Finite type is equivalent to admitting bounded local-presentation and
overlap data. This criterion asserts existence of codes, not their global
realization or uniqueness up to isomorphism. -/
theorem isFiniteType_iff_exists_overlapCode (M : SheafOfModules.{u} R) :
    M.IsFiniteType ↔ ∃ D : FiniteTypeOverlapCode R, D.Presents M := by
  constructor
  · intro hM
    letI := hM
    exact exists_finiteTypeOverlapCode M
  · rintro ⟨D, hD⟩
    exact hD.isFiniteType

/- The finite local-generator data already provide a genuine bounded code:
each generator index is finite, hence countable.  The cardinal-generated
smallness theorem supplies the set-sized family of such codes. -/
theorem isKappaGenerated_of_isFiniteType (M : SheafOfModules.{u} R)
    [M.IsFiniteType] : M.IsKappaGenerated Cardinal.aleph0 := by
  obtain ⟨q, hq⟩ := IsFiniteType.exists_localGeneratorsData M
  refine ⟨q, fun i ↦ ?_⟩
  letI : (q.generators i).IsFiniteType := hq.isFiniteType i
  exact Cardinal.mk_le_aleph0

theorem finiteType_essentiallySmall_code :
    ∃ (Q : ObjectProperty (SheafOfModules.{u} R)),
      ObjectProperty.Small.{max u v u'} Q ∧
        (IsFiniteType : ObjectProperty (SheafOfModules.{u} R)) ≤ Q.isoClosure := by
  let P : ObjectProperty (SheafOfModules.{u} R) :=
    fun M ↦ M.IsKappaGenerated Cardinal.aleph0
  obtain ⟨Q, hQ, hPQ⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le' P
  refine ⟨Q, hQ, ?_⟩
  intro M hM
  exact hPQ M (isKappaGenerated_of_isFiniteType (R := R) M)

/-- Finite-type module sheaves admit representatives in the maximum of the coefficient,
site-object and site-morphism universes, without the successor needed for the ambient
module-sheaf category. In particular, when all three universes are `u`, the bound is `u`.
The site universes remain in the bound for a general, possibly larger site. -/
@[stacks 01BC "essential smallness"]
instance IsFiniteType.essentiallySmall :
    ObjectProperty.EssentiallySmall.{max u v u'}
      (IsFiniteType : ObjectProperty (SheafOfModules.{u} R)) := by
  obtain ⟨Q, hQ, hP⟩ := finiteType_essentiallySmall_code (R := R)
  exact ⟨Q, hQ, hP⟩

end Representatives

end SheafOfModules
