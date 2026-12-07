module

public import ReasLib.CategoryTheory.Fibered.Gerbe.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.AbelianAutomorphisms.Sections
public import ReasLib.CategoryTheory.Sites.Descent.HomSheaf.Automorphism
public import ReasLib.CategoryTheory.Sites.Descent.AbsoluteGlueing
public import ReasLib.CategoryTheory.Sites.Descent.SmallModel
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bands of gerbes

The projection-level `Automorphism.IsAbelian` class is the canonical abelianity owner. It owns the
`CommGrpCat`/`AddCommGrpCat` automorphism sheaves and their conjugation maps. A band of a gerbe is a
global additive sheaf equipped, merely nonemptily, with local comparison isomorphisms compatible
with same-fiber conjugation. `Band.Comparison.IsCoherent` separately records compatibility with
base restriction, which is required for existence of a compatible global isomorphism. The raw
comparison data remains available for arbitrary prestacks in groupoids.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

/-- Use the canonical stack's proved Hom-sheaf field directly throughout this file. -/
local instance bandGerbePrestack
    {C : Type uC} [Category.{vC} C] {S : Type uS} [Category.{vS} S]
    {J : GrothendieckTopology C} {p : S ⥤ C} [IsGerbe J p] :
    Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J :=
  Pseudofunctor.IsStack.toIsPrestack

/-! ## Projection-level band owner -/

namespace Functor.IsFibered.InGroupoids

variable {C' : Type uC} [Category.{vC} C']
variable {S' : Type uS} [Category.{vS} S']

/-! The restriction comparison below uses the composition isomorphism of the existing selected
cleavage. Its forward map is conjugation from `(g ≫ f)⁎x` to `g⁎(f⁎x)`; the inverse is
conjugation by the inverse composition isomorphism. No inverse is selected from an `IsIso` proof. -/

/-- The sectionwise canonical comparison for restriction of an automorphism sheaf. -/
noncomputable def Automorphism.addComm.sheaf.pullbackAppIso
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p] [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U) (T : (Over V)ᵒᵖ) :
    (((J.overMapPullback AddCommGrpCat f).obj
      (Automorphism.addComm.sheaf p J x)).1.obj T) ≅
      ((Automorphism.addComm.sheaf p J ((Functor.Chosen.reindex p f).obj x)).1.obj T) :=
  (Functor.Chosen.Reindex.compIsoApp p f T.unop.hom x).conj.toAdditive.toAddCommGrpIso

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison commutes with restriction in the slice site. -/
theorem Automorphism.addComm.sheaf.pullbackAppIso_naturality
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p] [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U)
    {T T' : (Over V)ᵒᵖ} (g : T ⟶ T') :
    (((J.overMapPullback AddCommGrpCat f).obj
      (Automorphism.addComm.sheaf p J x)).1.map g) ≫
        (Automorphism.addComm.sheaf.pullbackAppIso p J f x T').hom =
      (Automorphism.addComm.sheaf.pullbackAppIso p J f x T).hom ≫
        (Automorphism.addComm.sheaf p J ((Functor.Chosen.reindex p f).obj x)).1.map g :=
  by
    have component (W : (Over V)ᵒᵖ)
        (b : (((Functor.fiberPseudofunctor p).presheafHom x x).obj
          ((Over.map f).op.obj W))) :
        (((Functor.fiberPseudofunctor p).overMapCompPresheafHomIso x x f).hom.app W) b =
          (Automorphism.addComm.sheaf.pullbackAppIso p J f x W).hom b := by
      dsimp [Pseudofunctor.overMapCompPresheafHomIso]
      simp only [Pseudofunctor.mapComp'_eq_mapComp]
      change ((Functor.Chosen.Reindex.compIsoApp p f W.unop.hom x).inv ≫ b) ≫
          (Functor.Chosen.Reindex.compIsoApp p f W.unop.hom x).hom =
        (Functor.Chosen.Reindex.compIsoApp p f W.unop.hom x).inv ≫ b ≫
          (Functor.Chosen.Reindex.compIsoApp p f W.unop.hom x).hom
      exact Category.assoc _ _ _
    ext a
    have h := ConcreteCategory.congr_hom
      (((Functor.fiberPseudofunctor p).overMapCompPresheafHomIso x x f).hom.naturality g) a
    change (((Functor.fiberPseudofunctor p).overMapCompPresheafHomIso x x f).hom.app T')
        (((Functor.fiberPseudofunctor p).presheafHom x x).map ((Over.map f).op.map g) a) =
      (((Functor.fiberPseudofunctor p).presheafHom
        ((Functor.Chosen.reindex p f).obj x) ((Functor.Chosen.reindex p f).obj x)).map g)
        ((((Functor.fiberPseudofunctor p).overMapCompPresheafHomIso x x f).hom.app T) a) at h
    rw [component, component] at h
    exact h

/-- The canonical pullback of an automorphism sheaf, with explicit maps in both directions. -/
noncomputable def Automorphism.addComm.sheaf.pullbackIso
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p] [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    (J.overMapPullback AddCommGrpCat f).obj (Automorphism.addComm.sheaf p J x) ≅
      Automorphism.addComm.sheaf p J ((Functor.Chosen.reindex p f).obj x) :=
  (fullyFaithfulSheafToPresheaf (J.over V) AddCommGrpCat).preimageIso
    (NatIso.ofComponents
      (Automorphism.addComm.sheaf.pullbackAppIso p J f x)
      (fun g ↦ Automorphism.addComm.sheaf.pullbackAppIso_naturality p J f x g))

/-- The pullback comparison acts on sections by conjugation by the cleavage composition map. -/
theorem Automorphism.addComm.sheaf.pullbackIso_hom_app
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p] [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U) (T : (Over V)ᵒᵖ) :
    (Automorphism.addComm.sheaf.pullbackIso p J f x).hom.hom.app T =
      (Automorphism.addComm.sheaf.pullbackAppIso p J f x T).hom := rfl

/-- The inverse pullback comparison has the explicit inverse conjugation formula. -/
theorem Automorphism.addComm.sheaf.pullbackIso_inv_app
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p] [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U) (T : (Over V)ᵒᵖ) :
    (Automorphism.addComm.sheaf.pullbackIso p J f x).inv.hom.app T =
      (Automorphism.addComm.sheaf.pullbackAppIso p J f x T).inv := rfl

namespace Band

namespace Descent

open GrothendieckTopology

variable (p : S' ⥤ C') [Functor.IsFibered.InGroupoids p]

/-- Every local object is a chart. In particular no object over a base is selected. -/
abbrev Chart := Σ U : C', p.Fiber U

/-- An arrow between local objects, expressed using the existing cleavage. -/
structure Edge (i j : Chart p) where
  arrow : i.1 ⟶ j.1
  hom : (Functor.Chosen.reindex p arrow).obj j.2 ⟶ i.2

variable [Automorphism.IsAbelian p]

/-- The additive diagram of all local automorphisms. Transitions are reindexing followed
by conjugation by the specified fiber morphism. No local isomorphism is chosen. -/
noncomputable def diagram : AbsoluteGlueing.AddCommDiagram C' where
  Index := Chart p
  base i := i.1
  value i := Automorphism.addComm.fiberValue p i.2
  Edge := Edge p
  arrow e := e.arrow
  map e := Automorphism.addComm.reindexMap p e.arrow _ ≫
    (Automorphism.addComm.fiberConj p e.hom).hom

/-- The raw global descent presheaf, with componentwise addition and explicit restriction.
The universe retains the chart indices; no resizing is hidden in this definition. -/
noncomputable def presheaf : C'ᵒᵖ ⥤ AddCommGrpCat.{max uC uS vC vS} :=
  (diagram p).presheaf

set_option backward.isDefEq.respectTransparency false in
/-- The compatible-family equations identify evaluation at isomorphic fiber objects by
the specified conjugation. The cleavage unit is cancelled using its naturality. -/
theorem section_conj {U V : C'} (s : (presheaf p).obj (Opposite.op U))
    (f : V ⟶ U) {x y : p.Fiber V} (e : x ≅ y) :
    e.conj (s.1 ⟨V, x⟩ f) = s.1 ⟨V, y⟩ f := by
  let u := Functor.Chosen.Reindex.idIsoApp p V x
  let k := u.symm ≪≫ e
  let edge : Edge p ⟨V, y⟩ ⟨V, x⟩ := ⟨𝟙 V, k.hom⟩
  have h := s.2 edge f
  change (Automorphism.addComm.fiberConj p k.hom).hom
      ((Functor.Chosen.reindex p (𝟙 V)).map (s.1 ⟨V, x⟩ f)) =
    s.1 ⟨V, y⟩ (𝟙 V ≫ f) at h
  rw [Automorphism.addComm.fiberConj_hom_apply] at h
  have hu : u.hom ≫ (Functor.Chosen.reindex p (𝟙 V)).map (s.1 ⟨V, x⟩ f) =
      (s.1 ⟨V, x⟩ f) ≫ u.hom :=
    ((Functor.Chosen.Reindex.idIso p V).hom.naturality (s.1 ⟨V, x⟩ f)).symm
  have h' := h.trans (congrArg (s.1 ⟨V, y⟩) (Category.id_comp f))
  change e.inv ≫ s.1 ⟨V, x⟩ f ≫ e.hom = _
  simpa only [k, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, reassoc_of% hu, Iso.hom_inv_id_assoc] using h'

/-- Evaluation at the reindexing of a specified local object. -/
noncomputable def localApp {U : C'} (x : p.Fiber U) (Y : (Over U)ᵒᵖ) :
    ((Over.forget U).op ⋙ presheaf p).obj Y ⟶
      (Automorphism.addComm.presheaf p x ⋙
        AddCommGrpCat.uliftFunctor.{max uC uS vC, vS}).obj Y :=
  AddCommGrpCat.ofHom
    { toFun s := ULift.up (s.1 ⟨Y.unop.left,
        (Functor.Chosen.reindex p Y.unop.hom).obj x⟩ (𝟙 Y.unop.left))
      map_zero' := rfl
      map_add' _ _ := rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation commutes with slice restrictions. The compatible-family equations account
both for cleavage composition and for conjugation by fiber morphisms. -/
theorem localApp_naturality {U : C'} (x : p.Fiber U)
    {Y Z : (Over U)ᵒᵖ} (f : Y ⟶ Z) :
    ((Over.forget U).op ⋙ presheaf p).map f ≫ localApp p x Z =
      localApp p x Y ≫ (Automorphism.addComm.presheaf p x ⋙
        AddCommGrpCat.uliftFunctor.{max uC uS vC, vS}).map f := by
  let F := Functor.fiberPseudofunctor p
  let c := F.mapComp' Y.unop.hom.op.toLoc f.unop.left.op.toLoc
    Z.unop.hom.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w])
  let e := (Cat.Hom.toNatIso c).symm.app x
  let edge : Edge p
      ⟨Z.unop.left, (Functor.Chosen.reindex p Z.unop.hom).obj x⟩
      ⟨Y.unop.left, (Functor.Chosen.reindex p Y.unop.hom).obj x⟩ :=
    ⟨f.unop.left, e.hom⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  have h := s.2 edge (𝟙 Y.unop.left)
  change (Automorphism.addComm.fiberConj p e.hom).hom
      ((Functor.Chosen.reindex p f.unop.left).map
        (s.1 ⟨Y.unop.left, (Functor.Chosen.reindex p Y.unop.hom).obj x⟩
          (𝟙 Y.unop.left))) =
    s.1 ⟨Z.unop.left, (Functor.Chosen.reindex p Z.unop.hom).obj x⟩
      (f.unop.left ≫ 𝟙 Y.unop.left) at h
  rw [Automorphism.addComm.fiberConj_hom_apply] at h
  change s.1 ⟨Z.unop.left, (Functor.Chosen.reindex p Z.unop.hom).obj x⟩
      (𝟙 Z.unop.left ≫ f.unop.left) =
    (F.presheafHom x x).map f
      (s.1 ⟨Y.unop.left, (Functor.Chosen.reindex p Y.unop.hom).obj x⟩
        (𝟙 Y.unop.left))
  dsimp [Pseudofunctor.presheafHom, Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  change s.1 ⟨Z.unop.left, (Functor.Chosen.reindex p Z.unop.hom).obj x⟩
      (𝟙 Z.unop.left ≫ f.unop.left) =
    e.inv ≫ (Functor.Chosen.reindex p f.unop.left).map
      (s.1 ⟨Y.unop.left, (Functor.Chosen.reindex p Y.unop.hom).obj x⟩
        (𝟙 Y.unop.left)) ≫ e.hom
  exact (congrArg (s.1 ⟨Z.unop.left,
    (Functor.Chosen.reindex p Z.unop.hom).obj x⟩) (Category.id_comp f.unop.left)).trans
      ((congrArg (s.1 ⟨Z.unop.left,
        (Functor.Chosen.reindex p Z.unop.hom).obj x⟩) (Category.comp_id f.unop.left)).symm.trans
          h.symm)

/-- The canonical local comparison map is evaluation, rather than an isomorphism parameter. -/
noncomputable def localHom {U : C'} (x : p.Fiber U) :
    (Over.forget U).op ⋙ presheaf p ⟶
      Automorphism.addComm.presheaf p x ⋙
        AddCommGrpCat.uliftFunctor.{max uC uS vC, vS} where
  app := localApp p x
  naturality {_ _} f := localApp_naturality p x f

/-- The canonical local automorphism sheaf in the raw descent universe. This local
construction requires only the prestack condition; it uses no gerbe existence property. -/
noncomputable def localSheaf (J : GrothendieckTopology C')
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U : C'} (x : p.Fiber U) :
    Sheaf (J.over U) AddCommGrpCat.{max uC uS vC vS} :=
  ⟨Automorphism.addComm.presheaf p x ⋙
      AddCommGrpCat.uliftFunctor.{max uC uS vC, vS},
    Presheaf.isSheaf_comp_of_isSheaf (J.over U) _ _
      (Automorphism.addComm.presheaf.isSheaf p J x)⟩

/-- The original `conjOfHom` transition, lifted to the raw descent universe. -/
noncomputable def localConj (J : GrothendieckTopology C')
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U : C'} {x y : p.Fiber U} (φ : x ⟶ y) :
    localSheaf p J x ≅ localSheaf p J y :=
  (fullyFaithfulSheafToPresheaf (J.over U)
    AddCommGrpCat.{max uC uS vC vS}).preimageIso
      (Functor.isoWhiskerRight
        ((sheafToPresheaf (J.over U) AddCommGrpCat).mapIso
          (Automorphism.addComm.sheaf.conjOfHom p J φ))
        AddCommGrpCat.uliftFunctor.{max uC uS vC, vS})

set_option backward.isDefEq.respectTransparency false in
/-- The forward evaluation maps commute with the existing conjugation transitions. -/
theorem localHom_naturality (J : GrothendieckTopology C')
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U : C'} {x y : p.Fiber U} (φ : x ⟶ y) :
    localHom p x ≫ (localConj p J φ).hom.hom = localHom p y := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  change ((Automorphism.addComm.sheaf.conjOfHom p J φ).hom.hom.app T)
      (s.1 ⟨T.unop.left, (Functor.Chosen.reindex p T.unop.hom).obj x⟩
        (𝟙 T.unop.left)) =
    s.1 ⟨T.unop.left, (Functor.Chosen.reindex p T.unop.hom).obj y⟩
      (𝟙 T.unop.left)
  rw [Automorphism.addComm.sheaf.conjOfHom_hom_app]
  let e : (Functor.Chosen.reindex p T.unop.hom).obj x ≅
      (Functor.Chosen.reindex p T.unop.hom).obj y :=
    ⟨(Functor.Chosen.reindex p T.unop.hom).map φ,
      fiberInverse T.unop.left _, comp_fiberInverse T.unop.left _,
      fiberInverse_comp T.unop.left _⟩
  change (Automorphism.addComm.fiberConj p e.hom).hom _ = _
  rw [Automorphism.addComm.fiberConj_hom_apply]
  exact section_conj p s (𝟙 T.unop.left) e

/-- The canonical automorphism-sheaf pullback comparison in the raw descent universe. -/
noncomputable def localPullbackIso (J : GrothendieckTopology C')
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    (J.overMapPullback AddCommGrpCat.{max uC uS vC vS} f).obj (localSheaf p J x) ≅
      localSheaf p J ((Functor.Chosen.reindex p f).obj x) :=
  (fullyFaithfulSheafToPresheaf (J.over V)
    AddCommGrpCat.{max uC uS vC vS}).preimageIso
      (Functor.isoWhiskerRight
        ((sheafToPresheaf (J.over V) AddCommGrpCat).mapIso
          (Automorphism.addComm.sheaf.pullbackIso p J f x))
        AddCommGrpCat.uliftFunctor.{max uC uS vC, vS})

set_option backward.isDefEq.respectTransparency false in
/-- The forward evaluation maps commute with the existing base-change comparison. -/
theorem localHom_coherent (J : GrothendieckTopology C')
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    whiskerLeft (Over.map f).op (localHom p x) ≫
        (localPullbackIso p J f x).hom.hom =
      localHom p ((Functor.Chosen.reindex p f).obj x) := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  change ((Functor.Chosen.Reindex.compIsoApp p f T.unop.hom x).conj
      (s.1 ⟨T.unop.left,
        (Functor.Chosen.reindex p (T.unop.hom ≫ f)).obj x⟩ (𝟙 T.unop.left))) =
    s.1 ⟨T.unop.left, (Functor.Chosen.reindex p T.unop.hom).obj
      ((Functor.Chosen.reindex p f).obj x)⟩ (𝟙 T.unop.left)
  exact section_conj p s (𝟙 T.unop.left)
    (Functor.Chosen.Reindex.compIsoApp p f T.unop.hom x)

/-- All actual isomorphisms between the restrictions of two specified fiber objects.
Keeping every witness as an index avoids selecting local isomorphisms. -/
abbrev IsoCoverIndex {U : C'} (x y : p.Fiber U) :=
  Σ V : C', Σ f : V ⟶ U,
    (Functor.Chosen.reindex p f).obj x ≅ (Functor.Chosen.reindex p f).obj y

omit [Automorphism.IsAbelian p] in
/-- The arrows on which the specified objects are actually isomorphic generate a cover.
This uses the gerbe's local injectivity owner directly; the quotient witness is eliminated
only in this proposition, without producing a choice of a cover or of its isomorphisms. -/
theorem isoCover_covering (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) :
    Sieve.ofArrows (fun i : IsoCoverIndex p x y ↦ i.1)
      (fun i ↦ i.2.1) ∈ J U := by
  let F := Functor.fiberIsoClassPresheaf p
  let qx : F.obj (Opposite.op U) := Quotient.mk'' x
  let qy : F.obj (Opposite.op U) := Quotient.mk'' y
  letI : Unique ((Limits.terminal (C'ᵒᵖ ⥤ Type uS)).obj (Opposite.op U)) :=
    Limits.Types.isTerminalEquivUnique _
      (Limits.IsTerminal.isTerminalObj
        ((evaluation C'ᵒᵖ (Type uS)).obj (Opposite.op U)) _ Limits.terminalIsTerminal)
  have hS := Presheaf.equalizerSieve_mem J (Limits.terminal.from F) qx qy
    (Subsingleton.elim _ _)
  apply J.superset_covering
    (S := Presheaf.equalizerSieve (F := F) (X := Opposite.op U) qx qy) _ hS
  intro V f hf
  change Quotient.mk'' ((Functor.Chosen.reindex p f).obj x) =
    Quotient.mk'' ((Functor.Chosen.reindex p f).obj y) at hf
  obtain ⟨e⟩ := Quotient.exact hf
  exact Sieve.ofArrows_mk (fun i : IsoCoverIndex p x y ↦ i.1)
    (fun i ↦ i.2.1) ⟨V, f, e⟩

section LocalTransport

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- All slice arrows equipped with an actual isomorphism of the restricted objects. -/
abbrev SliceIsoCoverIndex {U : C'} (x y : p.Fiber U) (Y : Over U) :=
  Σ Z : Over U, Σ _ : Z ⟶ Y,
    (Functor.Chosen.reindex p Z.hom).obj x ≅
      (Functor.Chosen.reindex p Z.hom).obj y

omit [Automorphism.IsAbelian p] in
/-- Actual local isomorphisms cover each slice object. The composition comparisons turn the
cover of the two reindexed objects into direct local isomorphisms; no representative is chosen. -/
theorem sliceIsoCover_covering (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) (target : Over U) :
    Sieve.ofArrows (fun i : SliceIsoCoverIndex p x y target ↦ i.1)
      (fun i ↦ i.2.1) ∈ (J.over U) target := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply J.superset_covering (S := Sieve.ofArrows
    (fun i : IsoCoverIndex p ((Functor.Chosen.reindex p target.hom).obj x)
      ((Functor.Chosen.reindex p target.hom).obj y) ↦ i.1) (fun i ↦ i.2.1))
    ?_ (isoCover_covering p J _ _)
  apply (Sieve.generate_le_iff _ _).2
  intro W f hf
  obtain ⟨i⟩ := hf
  let e := Functor.Chosen.Reindex.compIsoApp p target.hom i.2.1 x ≪≫
    i.2.2 ≪≫ (Functor.Chosen.Reindex.compIsoApp p target.hom i.2.1 y).symm
  exact Sieve.ofArrows_mk
    (fun i : SliceIsoCoverIndex p x y target ↦ i.1.left)
    (fun i ↦ i.2.1.left) ⟨Over.mk (i.2.1 ≫ target.hom), Over.homMk i.2.1, e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by an arbitrary local isomorphism commutes with restriction. This is the
local, rather than global-fiber, version needed for descent along the isomorphism cover. -/
theorem localConjMap_restrict {U : C'} (x y : p.Fiber U)
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y)
    (e : (Functor.Chosen.reindex p X.unop.hom).obj x ≅
      (Functor.Chosen.reindex p X.unop.hom).obj y) :
    (Automorphism.addComm.fiberConj p e.hom).hom ≫
        (Automorphism.addComm.presheaf p y).map f =
      (Automorphism.addComm.presheaf p x).map f ≫
        (Automorphism.addComm.fiberConj p
          (((Functor.fiberPseudofunctor p).presheafHomRestrictIso f e).hom)).hom := by
  ext a
  change (Automorphism.addComm.presheaf p y).map f
      ((Automorphism.addComm.fiberConj p e.hom).hom a) =
    (Automorphism.addComm.fiberConj p
      (((Functor.fiberPseudofunctor p).presheafHomRestrictIso f e).hom)).hom
        ((Automorphism.addComm.presheaf p x).map f a)
  rw [Automorphism.addComm.fiberConj_hom_apply,
    Automorphism.addComm.fiberConj_hom_apply]
  exact Pseudofunctor.presheafHom_map_local_conj (Functor.fiberPseudofunctor p) f e a

set_option backward.isDefEq.respectTransparency false in
/-- The local conjugation maps match on every overlap, because restrictions of any two
isomorphisms act by the same conjugation on an abelian automorphism group. -/
theorem transport_matching {U : C'} (x y : p.Fiber U) (Y : Over U)
    {W : Over U} {i j : SliceIsoCoverIndex p x y Y}
    (a : W ⟶ i.1) (b : W ⟶ j.1) (h : a ≫ i.2.1 = b ≫ j.2.1) :
    ((Automorphism.addComm.presheaf p x).map i.2.1.op ≫
        (Automorphism.addComm.fiberConj p i.2.2.hom).hom) ≫
        (Automorphism.addComm.presheaf p y).map a.op =
      ((Automorphism.addComm.presheaf p x).map j.2.1.op ≫
        (Automorphism.addComm.fiberConj p j.2.2.hom).hom) ≫
        (Automorphism.addComm.presheaf p y).map b.op := by
  rw [Category.assoc, localConjMap_restrict p x y a.op i.2.2, ← Category.assoc,
    ← Functor.map_comp, ← op_comp, h,
    Category.assoc, localConjMap_restrict p x y b.op j.2.2, ← Category.assoc,
    ← Functor.map_comp, ← op_comp]
  congr 1
  exact congrArg Iso.hom (Automorphism.addComm.fiberConj_eq_of_parallel p _ _)

/-- The canonical transport map on local sections, glued over all actual local isomorphisms.
The matching certificate is fully proved before it is used by the sheaf amalgamation owner. -/
noncomputable def transportApp (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) (Y : Over U) :
    (Automorphism.addComm.presheaf p x).obj (Opposite.op Y) ⟶
      (Automorphism.addComm.presheaf p y).obj (Opposite.op Y) :=
  (Automorphism.addComm.sheaf p J y).property.amalgamateOfArrows
    (fun i : SliceIsoCoverIndex p x y Y ↦ i.2.1)
    (sliceIsoCover_covering p J x y Y)
    (fun i ↦ (Automorphism.addComm.presheaf p x).map i.2.1.op ≫
      (Automorphism.addComm.fiberConj p i.2.2.hom).hom)
    (fun {_ _ _} a b h ↦ transport_matching p x y Y a b h)

/-- The glued transport restricts to conjugation by each specified local isomorphism. -/
theorem transportApp_map (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) {Y Z : Over U} (f : Z ⟶ Y)
    (e : (Functor.Chosen.reindex p Z.hom).obj x ≅
      (Functor.Chosen.reindex p Z.hom).obj y) :
    transportApp p J x y Y ≫ (Automorphism.addComm.presheaf p y).map f.op =
      (Automorphism.addComm.presheaf p x).map f.op ≫
        (Automorphism.addComm.fiberConj p e.hom).hom :=
  (Automorphism.addComm.sheaf p J y).property.amalgamateOfArrows_map _ _ _ _
    (⟨Z, f, e⟩ : SliceIsoCoverIndex p x y Y)

/-- Glued transport commutes with every slice restriction. -/
theorem transportApp_naturality (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) {Y Z : Over U} (f : Z ⟶ Y) :
    (Automorphism.addComm.presheaf p x).map f.op ≫ transportApp p J x y Z =
      transportApp p J x y Y ≫ (Automorphism.addComm.presheaf p y).map f.op := by
  apply (Automorphism.addComm.sheaf p J y).property.hom_ext_ofArrows
    (fun i : SliceIsoCoverIndex p x y Z ↦ i.2.1)
    (sliceIsoCover_covering p J x y Z)
  intro i
  change ((Automorphism.addComm.presheaf p x).map f.op ≫ transportApp p J x y Z) ≫
      (Automorphism.addComm.presheaf p y).map i.2.1.op =
    (transportApp p J x y Y ≫ (Automorphism.addComm.presheaf p y).map f.op) ≫
      (Automorphism.addComm.presheaf p y).map i.2.1.op
  rw [Category.assoc, transportApp_map p J x y i.2.1 i.2.2,
    ← Category.assoc, ← Functor.map_comp, ← op_comp,
    Category.assoc, ← Functor.map_comp, ← op_comp,
    transportApp_map p J x y (i.2.1 ≫ f) i.2.2]

/-- At a chart with a specified isomorphism, transport is its conjugation map. -/
theorem transportApp_eq_conj (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) (Y : Over U)
    (e : (Functor.Chosen.reindex p Y.hom).obj x ≅
      (Functor.Chosen.reindex p Y.hom).obj y) :
    transportApp p J x y Y = (Automorphism.addComm.fiberConj p e.hom).hom := by
  simpa only [op_id, Functor.map_id, Category.comp_id, Category.id_comp] using
    transportApp_map p J x y (𝟙 Y) e

/-- Gluing transport in opposite directions gives inverse maps. Both maps have already been
constructed by matching families, rather than selected using an invertibility certificate. -/
theorem transportApp_comp (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) (Y : Over U) :
    transportApp p J x y Y ≫ transportApp p J y x Y = 𝟙 _ := by
  apply (Automorphism.addComm.sheaf p J x).property.hom_ext_ofArrows
    (fun i : SliceIsoCoverIndex p x y Y ↦ i.2.1)
    (sliceIsoCover_covering p J x y Y)
  intro i
  change (transportApp p J x y Y ≫ transportApp p J y x Y) ≫
      (Automorphism.addComm.presheaf p x).map i.2.1.op =
    (𝟙 _) ≫ (Automorphism.addComm.presheaf p x).map i.2.1.op
  rw [Category.id_comp, Category.assoc, ← transportApp_naturality,
    ← Category.assoc, transportApp_map p J x y i.2.1 i.2.2,
    transportApp_eq_conj p J y x i.1 i.2.2.symm, Category.assoc]
  have h : (Automorphism.addComm.fiberConj p i.2.2.hom).hom ≫
      (Automorphism.addComm.fiberConj p i.2.2.symm.hom).hom = 𝟙 _ := by
    ext a
    change (Automorphism.addComm.fiberConj p i.2.2.symm.hom).hom
      ((Automorphism.addComm.fiberConj p i.2.2.hom).hom a) = a
    rw [Automorphism.addComm.fiberConj_hom_apply,
      Automorphism.addComm.fiberConj_hom_apply]
    simp only [Iso.symm_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  change (Automorphism.addComm.presheaf p x).map i.2.1.op ≫
    𝟙 ((Automorphism.addComm.presheaf p x).obj (Opposite.op i.1)) = _
  exact Category.comp_id _

/-- Canonical transport between automorphism sheaves over one base, obtained by gluing local
conjugation in both directions. This remains available when no global fiber isomorphism exists. -/
noncomputable def transportIso (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) :
    Automorphism.addComm.sheaf p J x ≅ Automorphism.addComm.sheaf p J y :=
  (fullyFaithfulSheafToPresheaf (J.over U) AddCommGrpCat).preimageIso
    { hom :=
        { app Y := transportApp p J x y Y.unop
          naturality {_ _} f := transportApp_naturality p J x y f.unop }
      inv :=
        { app Y := transportApp p J y x Y.unop
          naturality {_ _} f := transportApp_naturality p J y x f.unop }
      hom_inv_id := by
        apply NatTrans.ext
        funext Y
        exact transportApp_comp p J x y Y.unop
      inv_hom_id := by
        apply NatTrans.ext
        funext Y
        exact transportApp_comp p J y x Y.unop }

/-- The forward component is the specified sheaf amalgam. -/
theorem transportIso_hom_app (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) (Y : (Over U)ᵒᵖ) :
    (transportIso p J x y).hom.hom.app Y = transportApp p J x y Y.unop := rfl

/-- The inverse component is the same construction with its arguments exchanged. -/
theorem transportIso_inv_app (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) (Y : (Over U)ᵒᵖ) :
    (transportIso p J x y).inv.hom.app Y = transportApp p J y x Y.unop := rfl

/-- On a given fiber morphism the glued transport agrees with the original canonical
`conjOfHom`. This pins the descent maps to the existing automorphism-sheaf owner. -/
theorem transportIso_eq_conjOfHom (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} {x y : p.Fiber U} (φ : x ⟶ y) :
    transportIso p J x y = Automorphism.addComm.sheaf.conjOfHom p J φ := by
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  rw [transportIso_hom_app, Automorphism.addComm.sheaf.conjOfHom_hom_app]
  let e : x ≅ y :=
    ⟨φ, fiberInverse U φ, comp_fiberInverse U φ, fiberInverse_comp U φ⟩
  exact transportApp_eq_conj p J x y Y.unop
    ((Functor.Chosen.reindex p Y.unop.hom).mapIso e)

/-- Conjugations by specified fiber isomorphisms compose in their given order. -/
theorem fiberConj_comp {U : C'} {x y z : p.Fiber U} (e : x ≅ y) (e' : y ≅ z) :
    (Automorphism.addComm.fiberConj p e.hom).hom ≫
      (Automorphism.addComm.fiberConj p e'.hom).hom =
    (Automorphism.addComm.fiberConj p (e ≪≫ e').hom).hom := by
  ext a
  change (Automorphism.addComm.fiberConj p e'.hom).hom
      ((Automorphism.addComm.fiberConj p e.hom).hom a) =
    (Automorphism.addComm.fiberConj p (e ≪≫ e').hom).hom a
  rw [Automorphism.addComm.fiberConj_hom_apply,
    Automorphism.addComm.fiberConj_hom_apply, Automorphism.addComm.fiberConj_hom_apply]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]

/-- The local transports satisfy the cocycle law. The two isomorphism covers are used
successively only for separatedness; no common refinement or local isomorphism is selected. -/
theorem transportApp_trans (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y z : p.Fiber U) (Y : Over U) :
    transportApp p J x y Y ≫ transportApp p J y z Y = transportApp p J x z Y := by
  apply (Automorphism.addComm.sheaf p J z).property.hom_ext_ofArrows
    (fun i : SliceIsoCoverIndex p x y Y ↦ i.2.1)
    (sliceIsoCover_covering p J x y Y)
  intro i
  apply (Automorphism.addComm.sheaf p J z).property.hom_ext_ofArrows
    (fun j : SliceIsoCoverIndex p y z i.1 ↦ j.2.1)
    (sliceIsoCover_covering p J y z i.1)
  intro j
  let k := j.2.1 ≫ i.2.1
  let e := (Functor.fiberPseudofunctor p).presheafHomRestrictIso j.2.1.op i.2.2
  change ((transportApp p J x y Y ≫ transportApp p J y z Y) ≫
      (Automorphism.addComm.presheaf p z).map i.2.1.op) ≫
      (Automorphism.addComm.presheaf p z).map j.2.1.op =
    (transportApp p J x z Y ≫ (Automorphism.addComm.presheaf p z).map i.2.1.op) ≫
      (Automorphism.addComm.presheaf p z).map j.2.1.op
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← op_comp,
    ← transportApp_naturality p J y z k,
    ← Category.assoc, ← transportApp_naturality p J x y k,
    Category.assoc, ← transportApp_naturality p J x z k]
  rw [transportApp_eq_conj p J x y j.1 e,
    transportApp_eq_conj p J y z j.1 j.2.2,
    transportApp_eq_conj p J x z j.1 (e ≪≫ j.2.2),
    fiberConj_comp]

/-- The glued isomorphisms form the canonical cocycle of local automorphism sheaves. -/
theorem transportIso_trans (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y z : p.Fiber U) :
    transportIso p J x y ≪≫ transportIso p J y z = transportIso p J x z := by
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  exact transportApp_trans p J x y z Y.unop

/-- The glued transports commute with change of base through the existing explicit pullback
comparisons. Equality is checked on the cover of all actual local isomorphisms. -/
theorem transportIso_pullback (J : GrothendieckTopology C') [IsGerbe J p]
    {U V : C'} (f : V ⟶ U) (x y : p.Fiber U) :
    (J.overMapPullback AddCommGrpCat f).mapIso (transportIso p J x y) ≪≫
        Automorphism.addComm.sheaf.pullbackIso p J f y =
      Automorphism.addComm.sheaf.pullbackIso p J f x ≪≫
        transportIso p J ((Functor.Chosen.reindex p f).obj x)
          ((Functor.Chosen.reindex p f).obj y) := by
  let L := (J.overMapPullback AddCommGrpCat f).mapIso (transportIso p J x y) ≪≫
    Automorphism.addComm.sheaf.pullbackIso p J f y
  let R := Automorphism.addComm.sheaf.pullbackIso p J f x ≪≫
    transportIso p J ((Functor.Chosen.reindex p f).obj x)
      ((Functor.Chosen.reindex p f).obj y)
  change L = R
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  apply (Automorphism.addComm.sheaf p J ((Functor.Chosen.reindex p f).obj y)).property.hom_ext_ofArrows
    (fun i : SliceIsoCoverIndex p ((Functor.Chosen.reindex p f).obj x)
      ((Functor.Chosen.reindex p f).obj y) Y.unop ↦ i.2.1)
    (sliceIsoCover_covering p J _ _ Y.unop)
  intro i
  change L.hom.hom.app Y ≫
      (Automorphism.addComm.sheaf p J ((Functor.Chosen.reindex p f).obj y)).1.map i.2.1.op =
    R.hom.hom.app Y ≫
      (Automorphism.addComm.sheaf p J ((Functor.Chosen.reindex p f).obj y)).1.map i.2.1.op
  rw [← L.hom.hom.naturality i.2.1.op, ← R.hom.hom.naturality i.2.1.op]
  congr 1
  let cx := Functor.Chosen.Reindex.compIsoApp p f i.1.hom x
  let cy := Functor.Chosen.Reindex.compIsoApp p f i.1.hom y
  let e := cx ≪≫ i.2.2 ≪≫ cy.symm
  change transportApp p J x y ((Over.map f).obj i.1) ≫
      (Automorphism.addComm.sheaf.pullbackAppIso p J f y (Opposite.op i.1)).hom =
    (Automorphism.addComm.sheaf.pullbackAppIso p J f x (Opposite.op i.1)).hom ≫
      transportApp p J ((Functor.Chosen.reindex p f).obj x)
        ((Functor.Chosen.reindex p f).obj y) i.1
  rw [transportApp_eq_conj p J x y ((Over.map f).obj i.1) e,
    transportApp_eq_conj p J _ _ i.1 i.2.2]
  ext a
  change cy.conj ((Automorphism.addComm.fiberConj p e.hom).hom a) =
    (Automorphism.addComm.fiberConj p i.2.2.hom).hom (cx.conj a)
  rw [Automorphism.addComm.fiberConj_hom_apply, Automorphism.addComm.fiberConj_hom_apply]
  change cy.inv ≫ (e.inv ≫ a ≫ e.hom) ≫ cy.hom =
    i.2.2.inv ≫ (cx.inv ≫ a ≫ cx.hom) ≫ i.2.2.hom
  simp only [e, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Unit conjugation identifies fiber automorphisms with terminal slice sections. -/
noncomputable def fiberUnitIso {U : C'} (x : p.Fiber U) :
    Automorphism.addComm.fiberValue p x ≅
      (Automorphism.addComm.presheaf p x).obj (Opposite.op (Over.mk (𝟙 U))) :=
  (Functor.Chosen.Reindex.idIsoApp p U x).conj.toAdditive.toAddCommGrpIso

/-- The unit identification turns terminal slice restriction into the original reindexing. -/
theorem fiberUnitIso_restrict {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    (fiberUnitIso p x).hom ≫
        (Automorphism.addComm.presheaf p x).map (Over.homMkTerminal f).op =
      Automorphism.addComm.reindexMap p f x := by
  ext a
  change ((Functor.fiberPseudofunctor p).presheafHom x x).map
      (Over.homMkTerminal f).op
      ((Functor.fiberPseudofunctor p).presheafHomObjHomEquiv a) =
    (Functor.Chosen.reindex p f).map a
  have ht : Over.homMkTerminal f = (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 U)) := by
    ext
    simp only [Over.homMkTerminal.left, Over.homMk_left]
  rw [ht]
  exact Pseudofunctor.presheafHom_map_from_terminal (Functor.fiberPseudofunctor p) f a

/-- Reindexing of additive automorphisms respects composition through the existing
cleavage comparison, rather than through a new identification of fibers. -/
theorem reindexMap_comp_conj {U V W : C'} (f : V ⟶ U) (g : W ⟶ V)
    (x : p.Fiber U) :
    Automorphism.addComm.reindexMap p (g ≫ f) x ≫
        (Automorphism.addComm.fiberConj p
          (Functor.Chosen.Reindex.compIsoApp p f g x).hom).hom =
      Automorphism.addComm.reindexMap p f x ≫
        Automorphism.addComm.reindexMap p g ((Functor.Chosen.reindex p f).obj x) := by
  ext a
  change (Automorphism.addComm.fiberConj p
      (Functor.Chosen.Reindex.compIsoApp p f g x).hom).hom
      ((Functor.Chosen.reindex p (g ≫ f)).map a) =
    (Functor.Chosen.reindex p g).map ((Functor.Chosen.reindex p f).map a)
  rw [Automorphism.addComm.fiberConj_hom_apply]
  have h := (Functor.Chosen.Reindex.compIso p f g).hom.naturality a
  change (Functor.Chosen.reindex p (g ≫ f)).map a ≫
      (Functor.Chosen.Reindex.compIsoApp p f g x).hom =
    (Functor.Chosen.Reindex.compIsoApp p f g x).hom ≫
      (Functor.Chosen.reindex p g).map ((Functor.Chosen.reindex p f).map a) at h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun b ↦ (Functor.Chosen.Reindex.compIsoApp p f g x).inv ≫ b) h

/-- Transport on the actual fiber automorphism groups. The two unit conjugations
remove identity reindexing from the terminal slice component. -/
noncomputable def fiberTransportIso (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) :
    Automorphism.addComm.fiberValue p x ≅ Automorphism.addComm.fiberValue p y :=
  fiberUnitIso p x ≪≫
    ((sheafToPresheaf (J.over U) AddCommGrpCat).mapIso
      (transportIso p J x y)).app (Opposite.op (Over.mk (𝟙 U))) ≪≫
    (fiberUnitIso p y).symm

/-- On a specified fiber isomorphism transport is its usual conjugation. -/
theorem fiberTransportIso_eq_conj (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} {x y : p.Fiber U} (e : x ≅ y) :
    fiberTransportIso p J x y = Automorphism.addComm.fiberConj p e.hom := by
  let ux := Functor.Chosen.Reindex.idIsoApp p U x
  let uy := Functor.Chosen.Reindex.idIsoApp p U y
  let e' := ux.symm ≪≫ e ≪≫ uy
  apply Iso.ext
  ext a
  change uy.hom ≫
      (transportApp p J x y (Over.mk (𝟙 U))) (ux.inv ≫ a ≫ ux.hom) ≫ uy.inv = _
  rw [transportApp_eq_conj p J x y (Over.mk (𝟙 U)) e']
  have hc := Automorphism.addComm.fiberConj_hom_apply p e' (ux.inv ≫ a ≫ ux.hom)
  erw [hc, Automorphism.addComm.fiberConj_hom_apply p e a]
  simp only [e', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The two transport maps are inverses also on the actual fiber groups. -/
theorem fiberTransportIso_symm (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y : p.Fiber U) :
    (fiberTransportIso p J x y).symm = fiberTransportIso p J y x := by
  apply Iso.ext
  rfl

/-- Fiber transport is the identity when its endpoints coincide. -/
theorem fiberTransportIso_self (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) :
    fiberTransportIso p J x x = Iso.refl _ := by
  rw [fiberTransportIso_eq_conj p J (Iso.refl x)]
  apply Iso.ext
  ext a
  rw [Automorphism.addComm.fiberConj_hom_apply]
  simp

/-- The normalized fiber transports satisfy the cocycle law. -/
theorem fiberTransportIso_trans (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x y z : p.Fiber U) :
    fiberTransportIso p J x y ≪≫ fiberTransportIso p J y z =
      fiberTransportIso p J x z := by
  let ux := Functor.Chosen.Reindex.idIsoApp p U x
  let uy := Functor.Chosen.Reindex.idIsoApp p U y
  let uz := Functor.Chosen.Reindex.idIsoApp p U z
  apply Iso.ext
  ext a
  have h := ConcreteCategory.congr_hom
    (transportApp_trans p J x y z (Over.mk (𝟙 U)))
      ((fiberUnitIso p x).hom a)
  change uz.hom ≫ (transportApp p J y z (Over.mk (𝟙 U)))
      (uy.inv ≫ (uy.hom ≫ (transportApp p J x y (Over.mk (𝟙 U)))
        (ux.inv ≫ a ≫ ux.hom) ≫ uy.inv) ≫ uy.hom) ≫ uz.inv =
    uz.hom ≫ (transportApp p J x z (Over.mk (𝟙 U)))
      (ux.inv ≫ a ≫ ux.hom) ≫ uz.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun b ↦ uz.hom ≫ b ≫ uz.inv) h

/-- After restriction to any actual local isomorphism, normalized transport is its
conjugation map. This gives a representative-free computation rule on every covering chart. -/
theorem fiberTransportIso_restrict (J : GrothendieckTopology C') [IsGerbe J p]
    {U V : C'} (x y : p.Fiber U) (f : V ⟶ U)
    (e : (Functor.Chosen.reindex p f).obj x ≅ (Functor.Chosen.reindex p f).obj y) :
    (fiberTransportIso p J x y).hom ≫ Automorphism.addComm.reindexMap p f y =
      Automorphism.addComm.reindexMap p f x ≫
        (Automorphism.addComm.fiberConj p e.hom).hom := by
  rw [← fiberUnitIso_restrict p f y]
  change (((fiberUnitIso p x).hom ≫ transportApp p J x y (Over.mk (𝟙 U))) ≫
      (fiberUnitIso p y).inv) ≫
      ((fiberUnitIso p y).hom ≫
        (Automorphism.addComm.presheaf p y).map (Over.homMkTerminal f).op) = _
  rw [Category.assoc, ← Category.assoc (fiberUnitIso p y).inv,
    Iso.inv_hom_id, Category.id_comp, Category.assoc,
    transportApp_map p J x y (Over.homMkTerminal f) e,
    ← Category.assoc, fiberUnitIso_restrict]

/-- A covering family detects homomorphisms into a fiber automorphism group. The proof
uses only the existing local automorphism sheaf and the explicit unit identification. -/
theorem fiberHom_ext_of_cover (J : GrothendieckTopology C') [IsGerbe J p]
    {ι : Type*} {U : C'} {V : ι → C'} (f : ∀ i, V i ⟶ U)
    (hf : Sieve.ofArrows V f ∈ J U) (y : p.Fiber U)
    {A : AddCommGrpCat.{vS}} {a b : A ⟶ Automorphism.addComm.fiberValue p y}
    (h : ∀ i, a ≫ Automorphism.addComm.reindexMap p (f i) y =
      b ≫ Automorphism.addComm.reindexMap p (f i) y) : a = b := by
  apply (cancel_mono (fiberUnitIso p y).hom).1
  apply (Automorphism.addComm.sheaf p J y).property.hom_ext_ofArrows
    (fun i ↦ Over.homMkTerminal (f i))
    (by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      convert hf using 1 <;> simp [Over.mk, Over.left])
  intro i
  change (a ≫ (fiberUnitIso p y).hom) ≫
      (Automorphism.addComm.presheaf p y).map (Over.homMkTerminal (f i)).op =
    (b ≫ (fiberUnitIso p y).hom) ≫
      (Automorphism.addComm.presheaf p y).map (Over.homMkTerminal (f i)).op
  rw [Category.assoc, Category.assoc, fiberUnitIso_restrict]
  exact h i

/-- Fiber transport commutes with the existing reindexing functor. This is proved by
checking the actual isomorphism cover after a second restriction. -/
theorem fiberTransportIso_reindex (J : GrothendieckTopology C') [IsGerbe J p]
    {U V : C'} (f : V ⟶ U) (x y : p.Fiber U) :
    Automorphism.addComm.reindexMap p f x ≫
        (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x)
          ((Functor.Chosen.reindex p f).obj y)).hom =
      (fiberTransportIso p J x y).hom ≫ Automorphism.addComm.reindexMap p f y := by
  let fx := (Functor.Chosen.reindex p f).obj x
  let fy := (Functor.Chosen.reindex p f).obj y
  apply fiberHom_ext_of_cover p J
    (fun i : IsoCoverIndex p fx fy ↦ i.2.1) (isoCover_covering p J fx fy) fy
  intro i
  let cx := Functor.Chosen.Reindex.compIsoApp p f i.2.1 x
  let cy := Functor.Chosen.Reindex.compIsoApp p f i.2.1 y
  let e := cx ≪≫ i.2.2 ≪≫ cy.symm
  change (Automorphism.addComm.reindexMap p f x ≫
      (fiberTransportIso p J fx fy).hom) ≫
      Automorphism.addComm.reindexMap p i.2.1 fy =
    ((fiberTransportIso p J x y).hom ≫ Automorphism.addComm.reindexMap p f y) ≫
      Automorphism.addComm.reindexMap p i.2.1 fy
  rw [Category.assoc, fiberTransportIso_restrict p J fx fy i.2.1 i.2.2,
    ← Category.assoc, ← reindexMap_comp_conj p f i.2.1 x,
    Category.assoc (fiberTransportIso p J x y).hom,
    ← reindexMap_comp_conj p f i.2.1 y,
    ← Category.assoc (fiberTransportIso p J x y).hom,
    fiberTransportIso_restrict p J x y (i.2.1 ≫ f) e]
  simp only [Category.assoc]
  rw [fiberConj_comp, fiberConj_comp]
  congr 1
  exact congrArg Iso.hom (Automorphism.addComm.fiberConj_eq_of_parallel p _ _)

/-- Coverwise equality of actual fiber automorphisms, via the existing Hom sheaf. -/
theorem fiberValue_ext_of_cover (J : GrothendieckTopology C') [IsGerbe J p]
    {ι : Type*} {U : C'} {V : ι → C'} (f : ∀ i, V i ⟶ U)
    (hf : Sieve.ofArrows V f ∈ J U) (y : p.Fiber U)
    {a b : Automorphism.addComm.fiberValue p y}
    (h : ∀ i, Automorphism.addComm.reindexMap p (f i) y a =
      Automorphism.addComm.reindexMap p (f i) y b) : a = b := by
  let aa : PUnit.{vS + 1} ⟶
      ((Functor.fiberPseudofunctor p).presheafHom y y).obj
        (Opposite.op (Over.mk (𝟙 U))) := ↾fun _ ↦ (fiberUnitIso p y).hom a
  let bb : PUnit.{vS + 1} ⟶
      ((Functor.fiberPseudofunctor p).presheafHom y y).obj
        (Opposite.op (Over.mk (𝟙 U))) := ↾fun _ ↦ (fiberUnitIso p y).hom b
  have he : aa = bb := by
    apply ((Functor.fiberPseudofunctor p).sheafHom J y y).property.hom_ext_ofArrows
      (fun i ↦ Over.homMkTerminal (f i))
      (by
        rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
        convert hf using 1 <;> simp [Over.mk, Over.left])
    intro i
    ext z
    change ((Functor.fiberPseudofunctor p).presheafHom y y).map
        (Over.homMkTerminal (f i)).op ((fiberUnitIso p y).hom a) =
      ((Functor.fiberPseudofunctor p).presheafHom y y).map
        (Over.homMkTerminal (f i)).op ((fiberUnitIso p y).hom b)
    exact (ConcreteCategory.congr_hom (fiberUnitIso_restrict p (f i) y) a).trans
      ((h i).trans (ConcreteCategory.congr_hom (fiberUnitIso_restrict p (f i) y) b).symm)
  have hab : (fiberUnitIso p y).hom a = (fiberUnitIso p y).hom b :=
    ConcreteCategory.congr_hom he PUnit.unit
  calc
    a = (fiberUnitIso p y).inv ((fiberUnitIso p y).hom a) :=
      (ConcreteCategory.congr_hom (fiberUnitIso p y).hom_inv_id a).symm
    _ = (fiberUnitIso p y).inv ((fiberUnitIso p y).hom b) := congrArg _ hab
    _ = b := ConcreteCategory.congr_hom (fiberUnitIso p y).hom_inv_id b

/-- The raw compatible family restricts along the existing reindexing functor. -/
theorem section_reindex {U V W : C'} (s : (presheaf p).obj (Opposite.op U))
    (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber V) :
    Automorphism.addComm.reindexMap p g x (s.1 ⟨V, x⟩ f) =
      s.1 ⟨W, (Functor.Chosen.reindex p g).obj x⟩ (g ≫ f) := by
  let edge : Edge p ⟨W, (Functor.Chosen.reindex p g).obj x⟩ ⟨V, x⟩ := ⟨g, 𝟙 _⟩
  have h := s.2 edge f
  change (Automorphism.addComm.fiberConj p (𝟙 _)).hom
      (Automorphism.addComm.reindexMap p g x (s.1 ⟨V, x⟩ f)) =
      s.1 ⟨W, (Functor.Chosen.reindex p g).obj x⟩ (g ≫ f) at h
  erw [Automorphism.addComm.fiberConj_hom_apply p (Iso.refl _)] at h
  simpa only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] using h

/-- The glued transport acts on every raw compatible family by changing its chart.
The proof uses all local isomorphisms only for separatedness. -/
theorem section_transport (J : GrothendieckTopology C') [IsGerbe J p]
    {U V : C'} (s : (presheaf p).obj (Opposite.op U)) (f : V ⟶ U)
    (x y : p.Fiber V) :
    (fiberTransportIso p J x y).hom (s.1 ⟨V, x⟩ f) = s.1 ⟨V, y⟩ f := by
  apply fiberValue_ext_of_cover p J
    (fun i : IsoCoverIndex p x y ↦ i.2.1) (isoCover_covering p J x y) y
  intro i
  have h := ConcreteCategory.congr_hom
    (fiberTransportIso_restrict p J x y i.2.1 i.2.2) (s.1 ⟨V, x⟩ f)
  change Automorphism.addComm.reindexMap p i.2.1 y
      ((fiberTransportIso p J x y).hom (s.1 ⟨V, x⟩ f)) =
    (Automorphism.addComm.fiberConj p i.2.2.hom).hom
      (Automorphism.addComm.reindexMap p i.2.1 x (s.1 ⟨V, x⟩ f)) at h
  rw [section_reindex p s f i.2.1 x] at h
  rw [section_reindex p s f i.2.1 y]
  refine h.trans ?_
  rw [Automorphism.addComm.fiberConj_hom_apply]
  exact section_conj p s (i.2.1 ≫ f) i.2.2

/-- Identity reindexing on automorphisms is the specified unit conjugation. -/
theorem reindexMap_id (U : C') (x : p.Fiber U) :
    Automorphism.addComm.reindexMap p (𝟙 U) x = (fiberUnitIso p x).hom := by
  ext a
  let u := Functor.Chosen.Reindex.idIsoApp p U x
  change (Functor.Chosen.reindex p (𝟙 U)).map a = u.inv ≫ a ≫ u.hom
  have hn := (Functor.Chosen.Reindex.idIso p U).hom.naturality a
  change a ≫ u.hom = u.hom ≫ (Functor.Chosen.reindex p (𝟙 U)).map a at hn
  have h := congrArg (fun b ↦ u.inv ≫ b) hn
  exact (h.trans (by simp only [Iso.inv_hom_id_assoc])).symm

/-- The explicit extension formula satisfies every transition equation before it is
packaged as a compatible family. -/
theorem extensionMap_edge (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) {i j : Chart p} (e : Edge p i j) (f : j.1 ⟶ U) :
    (Automorphism.addComm.reindexMap p f x ≫
        (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x) j.2).hom) ≫
        (diagram p).map e =
      Automorphism.addComm.reindexMap p (e.arrow ≫ f) x ≫
        (fiberTransportIso p J ((Functor.Chosen.reindex p (e.arrow ≫ f)).obj x) i.2).hom := by
  let fx := (Functor.Chosen.reindex p f).obj x
  let hx := (Functor.Chosen.reindex p e.arrow).obj fx
  let hj := (Functor.Chosen.reindex p e.arrow).obj j.2
  let c := Functor.Chosen.Reindex.compIsoApp p f e.arrow x
  let ie : hj ≅ i.2 :=
    ⟨e.hom, fiberInverse _ e.hom, comp_fiberInverse _ e.hom, fiberInverse_comp _ e.hom⟩
  change (Automorphism.addComm.reindexMap p f x ≫ (fiberTransportIso p J fx j.2).hom) ≫
      (Automorphism.addComm.reindexMap p e.arrow j.2 ≫
        (Automorphism.addComm.fiberConj p ie.hom).hom) = _
  rw [← fiberTransportIso_eq_conj p J ie]
  simp only [Category.assoc]
  rw [← reassoc_of% fiberTransportIso_reindex p J e.arrow fx j.2,
    ← Category.assoc (Automorphism.addComm.reindexMap p f x),
    ← reindexMap_comp_conj p f e.arrow x,
    ← fiberTransportIso_eq_conj p J c]
  simp only [Category.assoc, ← Iso.trans_hom]
  dsimp only [fx, hj]
  rw [fiberTransportIso_trans, fiberTransportIso_trans]

/-- A specified local automorphism extends to all charts by reindexing followed by
canonical glued transport. No chart object or local isomorphism is chosen. -/
noncomputable def extensionMap (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) :
    Automorphism.addComm.fiberValue p x →+ (presheaf p).obj (Opposite.op U) where
  toFun a := ⟨fun i f ↦ (fiberTransportIso p J
      ((Functor.Chosen.reindex p f).obj x) i.2).hom
        (Automorphism.addComm.reindexMap p f x a), by
    intro i j e f
    exact ConcreteCategory.congr_hom (extensionMap_edge p J x e f) a⟩
  map_zero' := by
    apply Subtype.ext
    funext i f
    change (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x) i.2).hom
      (Automorphism.addComm.reindexMap p f x 0) = 0
    simp only [map_zero]
  map_add' a b := by
    apply Subtype.ext
    funext i f
    change (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x) i.2).hom
        (Automorphism.addComm.reindexMap p f x (a + b)) =
      (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x) i.2).hom
          (Automorphism.addComm.reindexMap p f x a) +
        (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x) i.2).hom
          (Automorphism.addComm.reindexMap p f x b)
    rw [_root_.map_add, _root_.map_add]

/-- Evaluating an extended automorphism at its specified chart recovers it. -/
theorem extensionMap_evaluate (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) (a : Automorphism.addComm.fiberValue p x) :
    (extensionMap p J x a).1 ⟨U, x⟩ (𝟙 U) = a := by
  change (fiberTransportIso p J ((Functor.Chosen.reindex p (𝟙 U)).obj x) x).hom
    (Automorphism.addComm.reindexMap p (𝟙 U) x a) = a
  rw [fiberTransportIso_eq_conj p J (Functor.Chosen.Reindex.idIsoApp p U x).symm,
    reindexMap_id]
  erw [Automorphism.addComm.fiberConj_hom_apply p
    (Functor.Chosen.Reindex.idIsoApp p U x).symm]
  change (fiberUnitIso p x).inv ((fiberUnitIso p x).hom a) = a
  exact ConcreteCategory.congr_hom (fiberUnitIso p x).hom_inv_id a

/-- Extending the evaluation of a compatible family recovers the whole family. -/
theorem extensionMap_evaluate_section (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) (s : (presheaf p).obj (Opposite.op U)) :
    extensionMap p J x (s.1 ⟨U, x⟩ (𝟙 U)) = s := by
  apply Subtype.ext
  funext i f
  change (fiberTransportIso p J ((Functor.Chosen.reindex p f).obj x) i.2).hom
      (Automorphism.addComm.reindexMap p f x (s.1 ⟨U, x⟩ (𝟙 U))) = s.1 i f
  rw [section_reindex, Category.comp_id]
  exact section_transport p J s f _ _

/-- Evaluation and extension are explicit inverse maps on a chart carrying a specified
object. The larger universe is solely the raw compatible-family carrier. -/
noncomputable def evaluationIso (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) :
    (presheaf p).obj (Opposite.op U) ≅
      AddCommGrpCat.uliftFunctor.{max uC uS vC, vS}.obj
        (Automorphism.addComm.fiberValue p x) :=
  AddEquiv.toAddCommGrpIso
    { toFun s := ULift.up (s.1 ⟨U, x⟩ (𝟙 U))
      invFun a := extensionMap p J x a.down
      left_inv s := extensionMap_evaluate_section p J x s
      right_inv a := ULift.ext _ _ (extensionMap_evaluate p J x a.down)
      map_add' _ _ := rfl }

/-- The local comparison is the original evaluation map with its explicit extension inverse.
Both maps are built before the natural isomorphism is packaged. -/
noncomputable def localIso (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) :
    (Over.forget U).op ⋙ presheaf p ≅
      Automorphism.addComm.presheaf p x ⋙
        AddCommGrpCat.uliftFunctor.{max uC uS vC, vS} :=
  NatIso.ofComponents
    (fun Y ↦ evaluationIso p J ((Functor.Chosen.reindex p Y.unop.hom).obj x))
    (fun f ↦ localApp_naturality p x f)

/-- The forward map is exactly the canonical chart evaluation fixed above. -/
theorem localIso_hom (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) : (localIso p J x).hom = localHom p x := rfl

/-- Every chart restriction of the raw descent presheaf is a sheaf. -/
theorem local_isSheaf (J : GrothendieckTopology C') [IsGerbe J p]
    {U : C'} (x : p.Fiber U) :
    Presheaf.IsSheaf (J.over U) ((Over.forget U).op ⋙ presheaf p) :=
  (Presheaf.isSheaf_of_iso_iff (J := J.over U) (localIso p J x)).2
    (localSheaf p J x).property

/-- The sieve of arrows whose source carries a fiber object. Membership is a proposition,
so its arrows have the size of the base site, without retaining an object as data. -/
def objectSieve (U : C') : Sieve U where
  arrows {V} _ := Nonempty (p.Fiber V)
  downward_closed {_ _} _ hf g := hf.map (Functor.Chosen.reindex p g).obj

/-- The compatible-family presheaf already satisfies descent along the sieve of all
inhabited charts, independently of the gerbe or sheaf conditions. -/
theorem isSheafFor_objectSieve (U : C') :
    Presieve.IsSheafFor (presheaf p ⋙ CategoryTheory.forget AddCommGrpCat)
      (objectSieve p U).arrows := by
  intro s hs
  have hc := (Presieve.compatible_iff_sieveCompatible s).1 hs
  let tfun := fun (i : Chart p) (f : i.1 ⟶ U) ↦
    (s f ⟨i.2⟩).1 i (𝟙 i.1)
  have ht : ∀ {i j} (e : Edge p i j) (f : j.1 ⟶ U),
      (diagram p).map e (tfun j f) = tfun i (e.arrow ≫ f) := by
    intro i j e f
    have hsf := (s f ⟨j.2⟩).2 e (𝟙 j.1)
    have hsc := congrArg (fun z ↦ z.1 i (𝟙 i.1)) (hc f e.arrow ⟨j.2⟩)
    change (s (e.arrow ≫ f) _).1 i (𝟙 i.1) =
      (s f ⟨j.2⟩).1 i (𝟙 i.1 ≫ e.arrow) at hsc
    change (diagram p).map e ((s f ⟨j.2⟩).1 j (𝟙 j.1)) = _ at hsf
    change (diagram p).map e ((s f ⟨j.2⟩).1 j (𝟙 j.1)) =
      (s f ⟨j.2⟩).1 i (e.arrow ≫ 𝟙 j.1) at hsf
    erw [Category.comp_id] at hsf
    erw [Category.id_comp] at hsc
    exact hsf.trans hsc.symm
  let t : (presheaf p).obj (Opposite.op U) := ⟨tfun, ht⟩
  refine ⟨t, ?_, ?_⟩
  · intro V f hf
    apply Subtype.ext
    funext i g
    have h := congrArg (fun z ↦ z.1 i (𝟙 i.1)) (hc f g hf)
    change (s (g ≫ f) _).1 i (𝟙 i.1) = (s f hf).1 i (𝟙 i.1 ≫ g) at h
    change (s (g ≫ f) _).1 i (𝟙 i.1) = (s f hf).1 i g
    erw [Category.id_comp] at h
    exact h
  · intro t' ht'
    apply Subtype.ext
    funext i g
    have h := congrArg (fun z ↦ z.1 i (𝟙 i.1)) (ht' g ⟨i.2⟩)
    change t'.1 i (𝟙 i.1 ≫ g) = (s g _).1 i (𝟙 i.1) at h
    change t'.1 i g = (s g _).1 i (𝟙 i.1)
    erw [Category.id_comp] at h
    exact h

omit [Automorphism.IsAbelian p] in
/-- The inhabited-chart sieve is stable under every base change without any assumption
that the fiber over the target is inhabited. -/
theorem objectSieve_pullback {U V : C'} (f : V ⟶ U) :
    (objectSieve p U).pullback f = objectSieve p V := rfl

/-- Local sheaf conditions and the all-chart descent equations give the actual global
sheaf condition. The inhabited-chart sieve itself supplies the first descent step. -/
theorem isSheaf (J : GrothendieckTopology C') [IsGerbe J p] :
    Presheaf.IsSheaf J (presheaf p) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR
  apply Presieve.isSheafFor_trans _ (objectSieve p U) R
    (isSheafFor_objectSieve p U)
  · intro V f hf
    rw [objectSieve_pullback]
    exact (isSheafFor_objectSieve p V).isSeparatedFor
  · intro V f hf
    obtain ⟨x⟩ := hf
    apply Presieve.isSheafFor_of_isSheaf_over J _
      (U := V) _ (R.pullback f) (J.pullback_stable f hR)
    change Presieve.IsSheaf (J.over V)
      (((Over.forget V).op ⋙ presheaf p) ⋙ CategoryTheory.forget AddCommGrpCat)
    exact (isSheaf_iff_isSheaf_of_type (J.over V) _).1
      (Presheaf.isSheaf_comp_of_isSheaf (J.over V)
        ((Over.forget V).op ⋙ presheaf p) (CategoryTheory.forget AddCommGrpCat)
        (local_isSheaf p J x))

/-- The global band sheaf in the raw descent universe. Its carrier, operations and
restriction maps are those of `AbsoluteGlueing.AddCommDiagram.presheaf`. -/
noncomputable def sheaf (J : GrothendieckTopology C') [IsGerbe J p] :
    Sheaf J AddCommGrpCat.{max uC uS vC vS} := ⟨presheaf p, isSheaf p J⟩

omit [Automorphism.IsAbelian p] in
/-- The gerbe's canonical local-surjectivity field makes the inhabited-chart sieve cover.
The quotient representative is eliminated only in this proposition. -/
theorem objectSieve_covering (J : GrothendieckTopology C') [IsGerbe J p] (U : C') :
    objectSieve p U ∈ J U := by
  let F := Functor.fiberIsoClassPresheaf p
  let t := Limits.terminal (C'ᵒᵖ ⥤ Type uS)
  letI : Unique (t.obj (Opposite.op U)) :=
    Limits.Types.isTerminalEquivUnique _
      (Limits.IsTerminal.isTerminalObj
        ((evaluation C'ᵒᵖ (Type uS)).obj (Opposite.op U)) _ Limits.terminalIsTerminal)
  have h := Presheaf.imageSieve_mem J (Limits.terminal.from F)
    (default : t.obj (Opposite.op U))
  apply J.superset_covering (S := Presheaf.imageSieve (Limits.terminal.from F)
    (default : t.obj (Opposite.op U))) _ h
  intro V f hf
  obtain ⟨q, _⟩ := hf
  exact Quotient.inductionOn q (fun x ↦ ⟨x⟩)

/-- The original universe bound suffices even when the fiber over `U` is empty. The cover
has only base arrows as data, and local fiber objects are used solely inside this proof. -/
theorem sections_small (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] (U : C') :
    Small.{vS} ((presheaf p).obj (Opposite.op U)) := by
  let T : J.Cover U := ⟨objectSieve p U, objectSieve_covering p J U⟩
  let F : Sheaf J (Type (max uC uS vC vS)) :=
    ⟨presheaf p ⋙ CategoryTheory.forget AddCommGrpCat,
      Presheaf.isSheaf_comp_of_isSheaf J _ _ (isSheaf p J)⟩
  apply Sheaf.sections_small_of_cover F T
  intro I
  obtain ⟨x⟩ := I.hf
  apply small_of_injective (f := fun s : (presheaf p).obj (Opposite.op I.Y) ↦
    s.1 ⟨I.Y, x⟩ (𝟙 I.Y))
  intro a b h
  exact (extensionMap_evaluate_section p J x a).symm.trans
    ((congrArg (extensionMap p J x) h).trans (extensionMap_evaluate_section p J x b))

/-- The global band in the original `vS` universe. Resizing uses the proved size bound
and mathlib's group-structure transport; no fiber object is selected as data. -/
noncomputable def smallSheaf (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] : Sheaf J AddCommGrpCat.{vS} := by
  letI (U : C'ᵒᵖ) : Small.{vS} ((sheaf p J).obj.obj U) := sections_small p J U.unop
  exact Sheaf.shrinkAddCommGrp (sheaf p J)

/-- The pointwise resizing equivalence exposes the actual all-chart sections of the band. -/
noncomputable def smallEquiv (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] (U : C'ᵒᵖ) :
    (smallSheaf p J).obj.obj U ≃+ (presheaf p).obj U := by
  letI (V : C'ᵒᵖ) : Small.{vS} ((sheaf p J).obj.obj V) := sections_small p J V.unop
  exact Shrink.addEquiv

/-- The small-model restriction is the raw compatible-family restriction transported
through the displayed resizing equivalence. -/
theorem smallEquiv_map (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U V : C'ᵒᵖ} (f : U ⟶ V)
    (a : (smallSheaf p J).obj.obj U) :
    smallEquiv.{uC, vC, uS, vS} p J V ((smallSheaf p J).obj.map f a) =
      (presheaf p).map f (smallEquiv.{uC, vC, uS, vS} p J U a) := by
  letI : ∀ W : C'ᵒᵖ, Small.{vS} ((presheaf p).obj W) :=
    fun W ↦ sections_small p J W.unop
  exact Sheaf.shrinkAddCommGrpPresheaf_map.{uC, vC, max uC uS vC vS, vS}
    (presheaf p) f a


/-- Evaluation in the original universe, with the explicit extension map as its inverse.
The resizing equivalence only changes the carrier of the same compatible families. -/
noncomputable def smallEvaluationIso (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U : C'} (x : p.Fiber U) :
    (smallSheaf p J).obj.obj (Opposite.op U) ≅ Automorphism.addComm.fiberValue p x :=
  AddEquiv.toAddCommGrpIso
    { toFun s := (smallEquiv p J (Opposite.op U) s).1 ⟨U, x⟩ (𝟙 U)
      invFun a := (smallEquiv p J (Opposite.op U)).symm (extensionMap p J x a)
      left_inv s := by
        apply (smallEquiv p J (Opposite.op U)).injective
        rw [AddEquiv.apply_symm_apply]
        exact extensionMap_evaluate_section p J x _
      right_inv a := by
        dsimp only
        rw [AddEquiv.apply_symm_apply]
        exact extensionMap_evaluate p J x a
      map_add' a b := by
        rw [_root_.map_add]
        rfl }

/-- The small-model evaluation commutes with restriction because the underlying all-chart
restriction does. This is the original evaluation formula, without a lifted target. -/
theorem smallEvaluationIso_naturality (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U : C'} (x : p.Fiber U)
    {Y Z : (Over U)ᵒᵖ} (f : Y ⟶ Z) :
    ((smallSheaf p J).over U).obj.map f ≫
        (smallEvaluationIso p J ((Functor.Chosen.reindex p Z.unop.hom).obj x)).hom =
      (smallEvaluationIso p J ((Functor.Chosen.reindex p Y.unop.hom).obj x)).hom ≫
        (Automorphism.addComm.presheaf p x).map f := by
  apply ConcreteCategory.hom_ext
  intro a
  have h := congrArg ULift.down (ConcreteCategory.congr_hom
    (localApp_naturality p x f) (smallEquiv p J (Opposite.op Y.unop.left) a))
  change (smallEquiv p J (Opposite.op Z.unop.left)
      ((smallSheaf p J).obj.map f.unop.left.op a)).1
        ⟨Z.unop.left, (Functor.Chosen.reindex p Z.unop.hom).obj x⟩ (𝟙 Z.unop.left) = _
  rw [smallEquiv_map]
  exact h

/-- The canonical comparison with each original local automorphism sheaf. Both directions
are the displayed evaluation and extension formulas, transported to the proved small model. -/
noncomputable def smallLocalIso (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U : C'} (x : p.Fiber U) :
    (smallSheaf p J).over U ≅ Automorphism.addComm.sheaf p J x :=
  (fullyFaithfulSheafToPresheaf (J.over U) AddCommGrpCat).preimageIso
    (NatIso.ofComponents
      (fun Y ↦ smallEvaluationIso p J ((Functor.Chosen.reindex p Y.unop.hom).obj x))
      (fun f ↦ smallEvaluationIso_naturality p J x f))

/-- Computation rule anchoring the local comparison to chart evaluation. -/
theorem smallLocalIso_hom_app (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U : C'} (x : p.Fiber U) (Y : (Over U)ᵒᵖ)
    (a : (smallSheaf p J).obj.obj (Opposite.op Y.unop.left)) :
    (smallLocalIso p J x).hom.hom.app Y a =
      (smallEquiv p J (Opposite.op Y.unop.left) a).1
        ⟨Y.unop.left, (Functor.Chosen.reindex p Y.unop.hom).obj x⟩ (𝟙 Y.unop.left) := rfl

/-- The small-model chart comparisons respect the original conjugation maps. -/
theorem smallLocalIso_naturality (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U : C'} {x y : p.Fiber U} (φ : x ⟶ y) :
    smallLocalIso p J x ≪≫ Automorphism.addComm.sheaf.conjOfHom p J φ =
      smallLocalIso p J y := by
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro a
  exact congrArg ULift.down (ConcreteCategory.congr_hom
    (congrArg (fun k ↦ k.app Y) (localHom_naturality p J φ))
    (smallEquiv p J (Opposite.op Y.unop.left) a))

/-- The small-model chart comparisons respect the original base-change comparison. -/
theorem smallLocalIso_coherent (J : GrothendieckTopology C') [IsGerbe J p]
    [UnivLE.{max uC vC, vS}] {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    (J.overMapPullback AddCommGrpCat f).mapIso (smallLocalIso p J x) ≪≫
        Automorphism.addComm.sheaf.pullbackIso p J f x =
      smallLocalIso p J ((Functor.Chosen.reindex p f).obj x) := by
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro a
  exact congrArg ULift.down (ConcreteCategory.congr_hom
    (congrArg (fun k ↦ k.app Y) (localHom_coherent p J f x))
    (smallEquiv p J (Opposite.op Y.unop.left) a))

end LocalTransport

/- The raw compatible-family carrier and its pointwise small model carry the same
restriction maps; every local comparison is chart evaluation with explicit extension inverse. -/

end Descent

/-- Lemma 8.11.8 (tag 0CJY), data layer: a comparison family from a global additive sheaf to the
canonical local automorphism sheaves, with its conjugation compatibility law. -/
@[stacks 0CJY "band comparison data"]
structure Comparison
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    (G : Sheaf J AddCommGrpCat.{vS}) where
  /-- The local comparison isomorphism over each base object and fiber object. -/
  iso : ∀ {U : C'} (x : p.Fiber U),
    G.over U ≅ Automorphism.addComm.sheaf p J x
  /-- Compatibility with conjugation by a fiber morphism. -/
  naturality : ∀ {U : C'} {x y : p.Fiber U} (φ : x ⟶ y),
    iso x ≪≫ Automorphism.addComm.sheaf.conjOfHom p J φ = iso y

attribute [stacks 0CJY "band local comparison isomorphism"]
  CategoryTheory.Functor.IsFibered.InGroupoids.Band.Comparison.iso
attribute [stacks 0CJY "band comparison conjugation compatibility"]
  CategoryTheory.Functor.IsFibered.InGroupoids.Band.Comparison.naturality

/-- Cross-base compatibility of a comparison family. This is additional to the same-fiber
condition in `Comparison`: after restriction along `f`, the comparison agrees with the one for
`f⁎x` through the canonical automorphism-sheaf pullback isomorphism. -/
def Comparison.IsCoherent
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [Functor.IsFibered.InGroupoids p] [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {G : Sheaf J AddCommGrpCat.{vS}} (c : Comparison p J G) : Prop :=
  ∀ {U V : C'} (f : V ⟶ U) (x : p.Fiber U),
    (J.overMapPullback AddCommGrpCat f).mapIso (c.iso x) ≪≫
        Automorphism.addComm.sheaf.pullbackIso p J f x =
      c.iso ((Functor.Chosen.reindex p f).obj x)

namespace Descent

/-- The comparison family of the explicitly glued band. The component maps are evaluation,
with extension as inverse, and conjugation compatibility is already proved. -/
noncomputable def comparison (p : S' ⥤ C') (J : GrothendieckTopology C')
    [IsGerbe J p] [Automorphism.IsAbelian p] [UnivLE.{max uC vC, vS}] :
    Comparison p J (smallSheaf p J) where
  iso := smallLocalIso p J
  naturality := smallLocalIso_naturality p J

/-- The explicitly glued comparison family is coherent under every base restriction. -/
theorem comparison_coherent (p : S' ⥤ C') (J : GrothendieckTopology C')
    [IsGerbe J p] [Automorphism.IsAbelian p] [UnivLE.{max uC vC, vS}] :
    (comparison p J).IsCoherent :=
  fun {_ _} f x ↦ smallLocalIso_coherent p J f x

end Descent

/-- An isomorphism between the global sheaves underlying two band comparisons is compatible when
its restriction identifies their local comparison isomorphisms. -/
@[stacks 0CJY "compatible isomorphism of band comparisons"]
def Comparison.IsCompatibleIso
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {G H : Sheaf J AddCommGrpCat.{vS}}
    (c : Comparison p J G) (d : Comparison p J H) (e : G ≅ H) : Prop :=
  ∀ {U : C'} (x : p.Fiber U),
    (J.overPullback AddCommGrpCat U).mapIso e ≪≫ d.iso x = c.iso x

/-- The identity isomorphism is compatible with a band comparison. -/
@[stacks 0CJY "compatible band comparison reflexivity"]
theorem Comparison.IsCompatibleIso.refl
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {G : Sheaf J AddCommGrpCat.{vS}} (c : Comparison p J G) :
    c.IsCompatibleIso c (Iso.refl G) := by
  intro U x
  simp

/-- The inverse of a compatible isomorphism is compatible in the reverse direction. -/
@[stacks 0CJY "compatible band comparison symmetry"]
theorem Comparison.IsCompatibleIso.symm
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {G H : Sheaf J AddCommGrpCat.{vS}}
    {c : Comparison p J G} {d : Comparison p J H} {e : G ≅ H}
    (he : c.IsCompatibleIso d e) :
    d.IsCompatibleIso c e.symm := sorry

/-- Compatible isomorphisms of band comparisons compose. -/
@[stacks 0CJY "compatible band comparison transitivity"]
theorem Comparison.IsCompatibleIso.trans
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {G H K : Sheaf J AddCommGrpCat.{vS}}
    {c : Comparison p J G} {d : Comparison p J H} {k : Comparison p J K}
    {e : G ≅ H} {f : H ≅ K}
    (he : c.IsCompatibleIso d e) (hf : d.IsCompatibleIso k f) :
    c.IsCompatibleIso k (e ≪≫ f) := sorry

/-- Two compatible isomorphisms for fixed weak comparison data coincide. Cross-base coherence
is needed for existence, but not for this at-most-one statement. -/
theorem Comparison.compatibleIso_eq
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [IsGerbe J p] [Automorphism.IsAbelian p]
    {G H : Sheaf J AddCommGrpCat.{vS}}
    (c : Comparison p J G) (d : Comparison p J H) (e e' : G ≅ H)
    (he : c.IsCompatibleIso d e) (he' : c.IsCompatibleIso d e') :
    e = e' := by
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let T : J.Cover U.unop :=
    ⟨Descent.objectSieve p U.unop, Descent.objectSieve_covering p J U.unop⟩
  apply H.property.hom_ext T
  intro I
  rw [← e.hom.hom.naturality I.f.op, ← e'.hom.hom.naturality I.f.op]
  congr 1
  obtain ⟨x⟩ := I.hf
  have hlocal : (J.overPullback AddCommGrpCat I.Y).mapIso e =
      (J.overPullback AddCommGrpCat I.Y).mapIso e' := by
    apply Iso.ext
    apply (cancel_mono (d.iso x).hom).mp
    exact congrArg Iso.hom ((he x).trans (he' x).symm)
  exact congrArg (fun k ↦ k.hom.hom.app (Opposite.op (Over.mk (𝟙 I.Y)))) hlocal

/-! The covering family contains every local object, so forming it never chooses a point of a
fiber. Local inhabitedness is used only in the proof that its generated sieve covers. -/

/-- All arrows to `U` equipped with an object over their source. -/
abbrev Comparison.CoverIndex (p : S' ⥤ C') (U : C') :=
  Σ V : C', (V ⟶ U) × p.Fiber V

/-- The arrows carrying local objects generate a covering sieve. -/
theorem Comparison.coverIndex_covering
    {p : S' ⥤ C'} {J : GrothendieckTopology C'} [IsGerbe J p] (U : C') :
    Sieve.ofArrows (fun i : CoverIndex p U ↦ i.1) (fun i ↦ i.2.1) ∈ J U := by
  let F := Functor.fiberIsoClassPresheaf p
  let t := (Limits.terminal.from ((Functor.const C'ᵒᵖ).obj PUnit.{uS + 1})).app
    (Opposite.op U) PUnit.unit
  have hS := Presheaf.imageSieve_mem J (Limits.terminal.from F)
    (U := Opposite.op U) t
  apply J.superset_covering (S := Presheaf.imageSieve (Limits.terminal.from F) t) _ hS
  intro V f hf
  obtain ⟨q, _⟩ := hf
  obtain ⟨x, _⟩ := Quotient.exists_rep q
  exact Sieve.ofArrows_mk
    (fun i : Comparison.CoverIndex p U ↦ i.1) (fun i ↦ i.2.1) ⟨V, f, x⟩

section CompatibleGlueing

set_option backward.isDefEq.respectTransparency false

variable {p : S' ⥤ C'} {J : GrothendieckTopology C'}
  [IsGerbe J p] [Automorphism.IsAbelian p]
  {G H : Sheaf J AddCommGrpCat.{vS}}

/-- The local map on terminal sections of the slice, explicitly composed from the comparisons. -/
noncomputable def Comparison.compatibleLocalMap
    (c : Comparison p J G) (d : Comparison p J H) {V : C'} (x : p.Fiber V) :
    G.1.obj (Opposite.op V) ⟶ H.1.obj (Opposite.op V) :=
  (c.iso x ≪≫ (d.iso x).symm).hom.hom.app (Opposite.op (Over.mk (𝟙 V)))

/-- Ratios of isomorphisms agree when their forward maps commute with a common map.
Only the given comparison isomorphisms are cancelled; no inverse of the common map is used. -/
theorem Comparison.isoRatio_eq_of_hom_comp {D : Type*} [Category D]
    {A B X Y : D} (i : A ≅ X) (j : B ≅ X) (i' : A ≅ Y) (j' : B ≅ Y)
    (t : X ⟶ Y) (hi : i.hom ≫ t = i'.hom) (hj : j.hom ≫ t = j'.hom) :
    i ≪≫ j.symm = i' ≪≫ j'.symm := by
  apply Iso.ext
  apply (cancel_mono j'.hom).mp
  change (i.hom ≫ j.inv) ≫ j'.hom = (i'.hom ≫ j'.inv) ≫ j'.hom
  calc
    _ = (i.hom ≫ j.inv) ≫ (j.hom ≫ t) := by rw [hj]
    _ = i.hom ≫ t := by simp [Category.assoc]
    _ = i'.hom := hi
    _ = _ := by simp [Category.assoc]

/-- Coherence cancels the common automorphism-sheaf transition in the ratio of comparisons. -/
theorem Comparison.compatibleLocalIso_pullback
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    (J.overMapPullback AddCommGrpCat f).mapIso (c.iso x ≪≫ (d.iso x).symm) =
      c.iso ((Functor.Chosen.reindex p f).obj x) ≪≫
        (d.iso ((Functor.Chosen.reindex p f).obj x)).symm := by
  rw [Functor.mapIso_trans, Functor.mapIso_symm]
  exact Comparison.isoRatio_eq_of_hom_comp _ _ _ _
    (Automorphism.addComm.sheaf.pullbackIso p J f x).hom
    (congrArg Iso.hom (hc f x)) (congrArg Iso.hom (hd f x))

/-- Each slice component of a comparison ratio is the terminal component for the reindexed object. -/
theorem Comparison.compatibleLocalMap_app
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) {U : C'} (x : p.Fiber U) (Y : Over U) :
    (c.iso x ≪≫ (d.iso x).symm).hom.hom.app (Opposite.op Y) =
      c.compatibleLocalMap d ((Functor.Chosen.reindex p Y.hom).obj x) := by
  let Y' := (Over.map Y.hom).obj (Over.mk (𝟙 Y.left))
  let a : Y' ⟶ Y := Over.homMk (𝟙 Y.left) (by simp [Y'])
  have hn := (c.iso x ≪≫ (d.iso x).symm).hom.hom.naturality a.op
  change G.1.map (𝟙 Y.left).op ≫
      (c.iso x ≪≫ (d.iso x).symm).hom.hom.app (Opposite.op Y') =
    (c.iso x ≪≫ (d.iso x).symm).hom.hom.app (Opposite.op Y) ≫
      H.1.map (𝟙 Y.left).op at hn
  simp only [op_id] at hn
  have hiG : G.1.map (𝟙 (Opposite.op Y.left)) = 𝟙 _ := G.1.map_id _
  have hiH : H.1.map (𝟙 (Opposite.op Y.left)) = 𝟙 _ := H.1.map_id _
  rw [hiG, hiH, Category.id_comp] at hn
  have hn' := hn.trans
    (Category.comp_id ((c.iso x ≪≫ (d.iso x).symm).hom.hom.app (Opposite.op Y)))
  have hp := congrArg
    (fun e : G.over Y.left ≅ H.over Y.left ↦
      e.hom.hom.app (Opposite.op (Over.mk (𝟙 Y.left))))
    (c.compatibleLocalIso_pullback d hc hd Y.hom x)
  exact hn'.symm.trans hp

/-- Restricting a terminal local comparison agrees with the comparison of its pullback object. -/
theorem Comparison.compatibleLocalMap_naturality
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) {U V : C'} (f : V ⟶ U) (x : p.Fiber U) :
    G.1.map f.op ≫ c.compatibleLocalMap d ((Functor.Chosen.reindex p f).obj x) =
      c.compatibleLocalMap d x ≫ H.1.map f.op := by
  let a : Over.mk f ⟶ Over.mk (𝟙 U) := Over.homMk f (by exact Category.comp_id f)
  have hn := (c.iso x ≪≫ (d.iso x).symm).hom.hom.naturality a.op
  change G.1.map f.op ≫ (c.iso x ≪≫ (d.iso x).symm).hom.hom.app
      (Opposite.op (Over.mk f)) = c.compatibleLocalMap d x ≫ H.1.map f.op at hn
  rw [c.compatibleLocalMap_app d hc hd x (Over.mk f)] at hn
  exact hn

/-- A same-fiber morphism cancels from the ratio of two comparison families. -/
theorem Comparison.compatibleLocalMap_eq_of_hom
    (c : Comparison p J G) (d : Comparison p J H) {U : C'}
    {x y : p.Fiber U} (e : x ⟶ y) :
    c.compatibleLocalMap d x = c.compatibleLocalMap d y := by
  have h : c.iso x ≪≫ (d.iso x).symm = c.iso y ≪≫ (d.iso y).symm :=
    Comparison.isoRatio_eq_of_hom_comp _ _ _ _
      (Automorphism.addComm.sheaf.conjOfHom p J e).hom
      (congrArg Iso.hom (c.naturality e)) (congrArg Iso.hom (d.naturality e))
  exact congrArg
    (fun e : G.over U ≅ H.over U ↦ e.hom.hom.app (Opposite.op (Over.mk (𝟙 U)))) h

/-- The local ratio is independent of the fiber object. Local connectedness is used through
local injectivity of fiber isomorphism classes, with quotient elimination only inside this proof. -/
theorem Comparison.compatibleLocalMap_eq
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) {U : C'} (x y : p.Fiber U) :
    c.compatibleLocalMap d x = c.compatibleLocalMap d y := by
  let F := Functor.fiberIsoClassPresheaf p
  let qx : F.obj (Opposite.op U) := Quotient.mk'' x
  let qy : F.obj (Opposite.op U) := Quotient.mk'' y
  letI : Unique ((Limits.terminal (C'ᵒᵖ ⥤ Type uS)).obj (Opposite.op U)) :=
    Limits.Types.isTerminalEquivUnique _
      (Limits.IsTerminal.isTerminalObj
        ((evaluation C'ᵒᵖ (Type uS)).obj (Opposite.op U)) _ Limits.terminalIsTerminal)
  have hS := Presheaf.equalizerSieve_mem J (Limits.terminal.from F) qx qy
    (Subsingleton.elim _ _)
  apply H.property.hom_ext
    (⟨Presheaf.equalizerSieve (F := F) (X := Opposite.op U) qx qy, hS⟩ : J.Cover U)
  intro I
  rw [← c.compatibleLocalMap_naturality d hc hd I.f x,
    ← c.compatibleLocalMap_naturality d hc hd I.f y]
  congr 1
  have hq := I.hf
  change Quotient.mk'' ((Functor.Chosen.reindex p I.f).obj x) =
    Quotient.mk'' ((Functor.Chosen.reindex p I.f).obj y) at hq
  obtain ⟨e⟩ := Quotient.exact hq
  exact c.compatibleLocalMap_eq_of_hom d e.hom

/-- Local comparison maps agree on overlaps, by coherence, local connectedness and conjugation
compatibility. The indices retain the objects themselves, rather than selecting them. -/
theorem Comparison.compatibleLocalMap_matching
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) (U : C')
    {W : C'} {i j : Comparison.CoverIndex p U}
    (a : W ⟶ i.1) (b : W ⟶ j.1) (h : a ≫ i.2.1 = b ≫ j.2.1) :
    (G.1.map i.2.1.op ≫ c.compatibleLocalMap d i.2.2) ≫ H.1.map a.op =
      (G.1.map j.2.1.op ≫ c.compatibleLocalMap d j.2.2) ≫ H.1.map b.op := by
  rw [Category.assoc, ← c.compatibleLocalMap_naturality d hc hd a i.2.2,
    ← Category.assoc, ← G.1.map_comp, ← op_comp,
    Category.assoc, ← c.compatibleLocalMap_naturality d hc hd b j.2.2,
    ← Category.assoc, ← G.1.map_comp, ← op_comp, h]
  congr 1
  exact c.compatibleLocalMap_eq d hc hd _ _

/-- Amalgamate the local comparison maps over all local objects above `U`. -/
noncomputable def Comparison.compatibleIsoHomApp
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) (U : C') :
    G.1.obj (Opposite.op U) ⟶ H.1.obj (Opposite.op U) :=
  H.property.amalgamateOfArrows
    (fun i : Comparison.CoverIndex p U ↦ i.2.1)
    (Comparison.coverIndex_covering (J := J) U)
    (fun i ↦ G.1.map i.2.1.op ≫ c.compatibleLocalMap d i.2.2)
    (fun {_ _ _} a b h ↦ c.compatibleLocalMap_matching d hc hd U a b h)

/-- The amalgam restricts to each of its specified local maps. -/
theorem Comparison.compatibleIsoHomApp_map
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent)
    {U V : C'} (f : V ⟶ U) (x : p.Fiber V) :
    c.compatibleIsoHomApp d hc hd U ≫ H.1.map f.op =
      G.1.map f.op ≫ c.compatibleLocalMap d x :=
  H.property.amalgamateOfArrows_map _ _ _ _
    (⟨V, f, x⟩ : Comparison.CoverIndex p U)

/-- The amalgamated maps commute with base restriction. -/
theorem Comparison.compatibleIsoHomApp_naturality
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent)
    {U V : C'} (f : V ⟶ U) :
    G.1.map f.op ≫ c.compatibleIsoHomApp d hc hd V =
      c.compatibleIsoHomApp d hc hd U ≫ H.1.map f.op := by
  apply H.property.hom_ext_ofArrows
    (fun i : Comparison.CoverIndex p V ↦ i.2.1)
    (Comparison.coverIndex_covering (J := J) V)
  intro i
  calc
    (G.1.map f.op ≫ c.compatibleIsoHomApp d hc hd V) ≫ H.1.map i.2.1.op =
        G.1.map f.op ≫ (G.1.map i.2.1.op ≫ c.compatibleLocalMap d i.2.2) := by
      rw [Category.assoc, Comparison.compatibleIsoHomApp_map]
    _ = G.1.map (i.2.1 ≫ f).op ≫ c.compatibleLocalMap d i.2.2 := by
      rw [op_comp, G.1.map_comp, Category.assoc]
    _ = (c.compatibleIsoHomApp d hc hd U ≫ H.1.map f.op) ≫ H.1.map i.2.1.op := by
      rw [Category.assoc, ← H.1.map_comp, ← op_comp,
        Comparison.compatibleIsoHomApp_map]

/-- The canonical global morphism obtained by sheaf amalgamation of the local comparisons. -/
noncomputable def Comparison.compatibleIsoHom
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) : G ⟶ H :=
  ObjectProperty.homMk
    { app U := c.compatibleIsoHomApp d hc hd U.unop
      naturality {_ _} f := c.compatibleIsoHomApp_naturality d hc hd f.unop }

/-- Restriction of the glued morphism is the original local sheaf morphism. -/
theorem Comparison.compatibleIsoHom_over
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) {U : C'} (x : p.Fiber U) :
    (J.overPullback AddCommGrpCat U).map (c.compatibleIsoHom d hc hd) =
      (c.iso x ≪≫ (d.iso x).symm).hom := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  change c.compatibleIsoHomApp d hc hd Y.unop.left =
    (c.iso x ≪≫ (d.iso x).symm).hom.hom.app Y
  rw [c.compatibleLocalMap_app d hc hd x Y.unop]
  have h := c.compatibleIsoHomApp_map d hc hd (𝟙 Y.unop.left)
    ((Functor.Chosen.reindex p Y.unop.hom).obj x)
  simpa only [op_id, Functor.map_id, Category.comp_id, Category.id_comp] using h

/-- Oppositely ordered local comparisons are explicit mutual inverses. -/
theorem Comparison.compatibleLocalMap_comp
    (c : Comparison p J G) (d : Comparison p J H) {U : C'} (x : p.Fiber U) :
    c.compatibleLocalMap d x ≫ d.compatibleLocalMap c x = 𝟙 _ := by
  change (((c.iso x ≪≫ (d.iso x).symm).hom ≫
    (c.iso x ≪≫ (d.iso x).symm).inv).hom.app _) = _
  rw [Iso.hom_inv_id]
  rfl

/-- Gluing the comparisons in both orders gives inverse global morphisms. -/
theorem Comparison.compatibleIsoHom_comp
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) :
    c.compatibleIsoHom d hc hd ≫ d.compatibleIsoHom c hd hc = 𝟙 G := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply G.property.hom_ext_ofArrows
    (fun i : Comparison.CoverIndex p U.unop ↦ i.2.1)
    (Comparison.coverIndex_covering (J := J) U.unop)
  intro i
  change (c.compatibleIsoHomApp d hc hd U.unop ≫
      d.compatibleIsoHomApp c hd hc U.unop) ≫ G.1.map i.2.1.op =
    (𝟙 _) ≫ G.1.map i.2.1.op
  rw [Category.id_comp, Category.assoc,
    ← d.compatibleIsoHomApp_naturality c hd hc i.2.1]
  change c.compatibleIsoHomApp d hc hd U.unop ≫
    (H.1.map i.2.1.op ≫ d.compatibleIsoHomApp c hd hc i.1) = _
  rw [← Category.assoc, c.compatibleIsoHomApp_map d hc hd i.2.1 i.2.2]
  have hV := d.compatibleIsoHomApp_map c hd hc (𝟙 i.1) i.2.2
  simp only [op_id, Functor.map_id, Category.comp_id, Category.id_comp] at hV
  rw [hV, Category.assoc, Comparison.compatibleLocalMap_comp, Category.comp_id]

/-- The canonical compatible isomorphism, with both maps constructed by amalgamation. -/
@[stacks 0CJY "glued compatible isomorphism of band comparisons"]
noncomputable def Comparison.compatibleIso
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) : G ≅ H where
  hom := c.compatibleIsoHom d hc hd
  inv := d.compatibleIsoHom c hd hc
  hom_inv_id := c.compatibleIsoHom_comp d hc hd
  inv_hom_id := d.compatibleIsoHom_comp c hd hc

/-- The glued comparison isomorphism respects the specified local comparisons. -/
@[stacks 0CJY "specification of the glued band comparison isomorphism"]
theorem Comparison.compatibleIso_spec
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) :
    c.IsCompatibleIso d (c.compatibleIso d hc hd) := by
  intro U x
  apply Iso.ext
  change (J.overPullback AddCommGrpCat U).map (c.compatibleIsoHom d hc hd) ≫
    (d.iso x).hom = (c.iso x).hom
  rw [c.compatibleIsoHom_over d hc hd x]
  simp

/-- Any compatible isomorphism equals the one obtained by gluing. -/
@[stacks 0CJY "uniqueness of the glued band comparison isomorphism"]
theorem Comparison.compatibleIso_unique
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent)
    (e : G ≅ H) (he : c.IsCompatibleIso d e) :
    e = c.compatibleIso d hc hd :=
  c.compatibleIso_eq d e _ he (c.compatibleIso_spec d hc hd)

/-- On a gerbe, two comparisons coherent under base restriction have a unique compatible
isomorphism. This proposition now follows from the explicit glued isomorphism. -/
@[stacks 0CJY "uniqueness of a coherent band comparison"]
theorem Comparison.existsUniqueCompatibleIso
    (c : Comparison p J G) (d : Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) :
    ∃! e : G ≅ H, c.IsCompatibleIso d e :=
  ⟨c.compatibleIso d hc hd, c.compatibleIso_spec d hc hd,
    fun e he ↦ c.compatibleIso_unique d hc hd e he⟩

end CompatibleGlueing

end Band

/-- Lemma 8.11.8 (tag 0CJY), predicate layer: a global additive sheaf is a band for a gerbe when
it admits a compatible comparison family with the gerbe's canonical local automorphism sheaves. -/
@[stacks 0CJY "band of an abelian gerbe"]
def IsBand
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [IsGerbe J p]
    [Automorphism.IsAbelian p]
    (G : Sheaf J AddCommGrpCat.{vS}) : Prop :=
  Nonempty (Band.Comparison p J G)

/-- Package comparison data into the projection-level band predicate. -/
@[stacks 0CJY "constructing a band from comparison data"]
theorem IsBand.ofComparison
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [IsGerbe J p]
    [Automorphism.IsAbelian p]
    {G : Sheaf J AddCommGrpCat.{vS}} (comparison : Band.Comparison p J G) :
    IsBand p J G := ⟨comparison⟩

/-- Expose comparison data from a projection-level band. -/
@[stacks 0CJY "band comparison witness"]
theorem IsBand.existsComparison
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [IsGerbe J p]
    [Automorphism.IsAbelian p]
    {G : Sheaf J AddCommGrpCat.{vS}} (hBand : IsBand p J G) :
    Nonempty (Band.Comparison p J G) := hBand

/-- A named comparison selected from a band witness.

`IsBand` is intentionally proposition-valued, so this is a convenience boundary rather than a
canonical comparison.  Consumers that own comparison data should pass the
`Band.Comparison` directly or use `Band.Choice`; the result itself is the named
comparison readout, so clients need not unfold this choice. -/
@[stacks 0CJY "selected comparison from a band witness"]
noncomputable def IsBand.comparison
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [IsGerbe J p]
    [Automorphism.IsAbelian p]
    {G : Sheaf J AddCommGrpCat.{vS}}
    (hBand : IsBand p J G) : Band.Comparison p J G :=
  Classical.choice hBand

/-- Bands with coherent comparison witnesses have isomorphic underlying global sheaves.
The source-facing weak band predicate alone does not supply cross-base coherence. -/
@[stacks 0CJY "uniqueness of the band up to isomorphism"]
theorem IsBand.nonemptyIso
    {p : S' ⥤ C'} {J : GrothendieckTopology C'}
    [IsGerbe J p]
    [Automorphism.IsAbelian p]
    {G H : Sheaf J AddCommGrpCat.{vS}}
    (c : Band.Comparison p J G) (d : Band.Comparison p J H)
    (hc : c.IsCoherent) (hd : d.IsCoherent) :
    Nonempty (G ≅ H) := by
  obtain ⟨e, _, _⟩ := c.existsUniqueCompatibleIso d hc hd
  exact ⟨e⟩

end Functor.IsFibered.InGroupoids

namespace Functor.IsFibered.InGroupoids.Band

/-- Explicit band comparison data over a prestack.

`Band.Choice` is the reusable Type-valued owner: its sheaf and comparison family are supplied as
data under exactly the hypotheses needed by `Band.Comparison`. The gerbe predicate is added only
by the companion `Choice.isBand` theorem. It deliberately does not store a second proposition-
valued `IsBand` field, since that property is determined by `comparison`. -/
@[stacks 0CJY "explicit band data choice"]
structure Choice
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    (p : S' ⥤ C') (J : GrothendieckTopology C')
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J] where
  /-- The global additive sheaf carried by the chosen band. -/
  sheaf : Sheaf J AddCommGrpCat.{vS}
  /-- The compatible comparison with the local automorphism sheaves. -/
  comparison : Comparison p J sheaf

attribute [stacks 0CJY "explicit band sheaf"] Choice.sheaf
attribute [stacks 0CJY "explicit band comparison"] Choice.comparison

namespace Choice

/-- Package an already supplied comparison as explicit band data.

This constructor is the preferred data-owner route: no witness is selected from a proposition. -/
@[stacks 0CJY "band data from an explicit comparison"]
def ofComparison
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    {G : Sheaf J AddCommGrpCat.{vS}}
    (c : Comparison p J G) :
    Choice p J :=
  ⟨G, c⟩

/-- A proposition-level existence witness gives mere existence of explicit band data.

Existential elimination stays in `Prop`. To construct Type-valued band data, supply a sheaf and
comparison to `ofComparison`. -/
@[stacks 0CJY "existence of band data from comparison existence"]
theorem ofExists
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [Functor.IsFibered.InGroupoids p]
    [Automorphism.IsAbelian p]
    [Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p) J]
    (h : ∃ G : Sheaf J AddCommGrpCat.{vS},
      Nonempty (Comparison p J G)) :
    Nonempty (Choice p J) := by
  obtain ⟨G, ⟨c⟩⟩ := h
  exact ⟨ofComparison c⟩

/-- The comparison carried by explicit band data determines its band predicate. -/
@[stacks 0CJY "band data satisfies the band predicate"]
theorem isBand
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p]
    (B : Choice p J) :
    Functor.IsFibered.InGroupoids.IsBand p J B.sheaf := ⟨B.comparison⟩

/-- Glue the canonical comparison between two coherent explicit band choices. -/
@[stacks 0CJY "glued comparison of explicit band choices"]
noncomputable def comparisonIso
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [IsGerbe J p] [Automorphism.IsAbelian p]
    (B B' : Choice p J)
    (hB : B.comparison.IsCoherent) (hB' : B'.comparison.IsCoherent) :
    B.sheaf ≅ B'.sheaf :=
  B.comparison.compatibleIso B'.comparison hB hB'

/-- The glued comparison between two band choices is compatible. -/
@[stacks 0CJY "specification of the glued comparison of explicit band choices"]
theorem comparisonIso_spec
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [IsGerbe J p] [Automorphism.IsAbelian p]
    (B B' : Choice p J)
    (hB : B.comparison.IsCoherent) (hB' : B'.comparison.IsCoherent) :
    B.comparison.IsCompatibleIso B'.comparison (comparisonIso B B' hB hB') :=
  B.comparison.compatibleIso_spec B'.comparison hB hB'

/-- Any compatible comparison between two band choices equals the glued one. -/
@[stacks 0CJY "uniqueness of the glued comparison of explicit band choices"]
theorem comparisonIso_unique
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [IsGerbe J p] [Automorphism.IsAbelian p]
    (B B' : Choice p J)
    (hB : B.comparison.IsCoherent) (hB' : B'.comparison.IsCoherent)
    (e : B.sheaf ≅ B'.sheaf)
    (he : B.comparison.IsCompatibleIso B'.comparison e) :
    e = comparisonIso B B' hB hB' :=
  B.comparison.compatibleIso_unique B'.comparison hB hB' e he

end Choice

end Functor.IsFibered.InGroupoids.Band

/-- Lemma 8.11.8: an abelian gerbe admits a global sheaf band with comparisons coherent under
base restriction. This records the compatibility of the sheaves constructed over varying base
objects in the proof of Tag 0CJY, as used in Tag 0CK0.

The universe bound is necessary because sections over an object with empty fibre are matching
families indexed by the site and can have size `max uC vC`; without it, the stated `vS`-valued
existence is false. -/
@[stacks 0CJY]
theorem IsGerbe.existsCoherentBandComparison
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [UnivLE.{max uC vC, vS}]
    [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p] :
    ∃ G : Sheaf J AddCommGrpCat.{vS},
      ∃ c : Functor.IsFibered.InGroupoids.Band.Comparison p J G,
        c.IsCoherent :=
  ⟨Functor.IsFibered.InGroupoids.Band.Descent.smallSheaf p J,
    Functor.IsFibered.InGroupoids.Band.Descent.comparison p J,
    Functor.IsFibered.InGroupoids.Band.Descent.comparison_coherent p J⟩

/-- An abelian gerbe admits a band in the weaker, same-fiber sense. -/
@[stacks 0CJY "existence of a band"]
theorem IsGerbe.existsBand
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [UnivLE.{max uC vC, vS}]
    [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p] :
    ∃ G : Sheaf J AddCommGrpCat.{vS},
      Functor.IsFibered.InGroupoids.IsBand p J G := by
  obtain ⟨G, c, _⟩ := IsGerbe.existsCoherentBandComparison (J := J) (p := p)
  exact ⟨G, ⟨c⟩⟩

namespace IsGerbe

/-- An abelian gerbe admits comparison data in the explicit shape used by `Band.Choice`.

This is a proposition-level bridge from the source existential theorems. It can be eliminated
within `Prop`, for example by `Band.Choice.ofExists`; Type-valued band data is supplied through
`Band.Choice.ofComparison` or the explicit descent construction. -/
@[stacks 0CJY "existence of explicit band comparison data"]
theorem existsBandComparison
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [UnivLE.{max uC vC, vS}]
    [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p] :
    ∃ G : Sheaf J AddCommGrpCat.{vS},
      Nonempty (Functor.IsFibered.InGroupoids.Band.Comparison p J G) :=
  IsGerbe.existsBand (J := J) (p := p)

/-- The band obtained by absolute gluing of all local automorphism sheaves.
Its local comparisons are evaluation on the canonical compatible families, with explicit
extension inverses. The pointwise small model preserves the original public universe. -/
@[stacks 0CJY "convenient selected band choice"]
noncomputable def bandChoice
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [UnivLE.{max uC vC, vS}]
    [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p] :
    Functor.IsFibered.InGroupoids.Band.Choice p J :=
  Functor.IsFibered.InGroupoids.Band.Choice.ofComparison
    (Functor.IsFibered.InGroupoids.Band.Descent.comparison p J)

/-- The convenient selected band satisfies the band predicate. -/
@[stacks 0CJY "specification of the convenient selected band"]
theorem bandChoice_spec
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [UnivLE.{max uC vC, vS}]
    [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p] :
    Functor.IsFibered.InGroupoids.IsBand p J (bandChoice (J := J) (p := p)).sheaf :=
  ⟨(bandChoice (J := J) (p := p)).comparison⟩


/-- The default band comparisons retain the cross-base coherence of the descent construction. -/
theorem bandChoice_coherent
    {C' : Type uC} [Category.{vC} C']
    {S' : Type uS} [Category.{vS} S']
    {J : GrothendieckTopology C'} {p : S' ⥤ C'}
    [UnivLE.{max uC vC, vS}] [IsGerbe J p]
    [Functor.IsFibered.InGroupoids.Automorphism.IsAbelian p] :
    (bandChoice (J := J) (p := p)).comparison.IsCoherent :=
  Functor.IsFibered.InGroupoids.Band.Descent.comparison_coherent p J

/- Data audit: `bandChoice` uses the explicit all-chart descent sheaf and its evaluation
comparisons. `Choice.ofExists` only packages existence within `Prop`; explicit band data is
packaged by `Choice.ofComparison`. Both the size bound used by `Shrink` and the matching equations
used by sheaf amalgamation are proved, as are the explicit inverse laws. -/

end IsGerbe

/- The comparison interface still accepts caller-supplied data; the default band above now
supplies the actual descended sheaf and evaluation isomorphisms directly. -/

end CategoryTheory
