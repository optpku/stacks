module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagram Transport of Homotopy-Colimit Presentations

This leaf transports a telescope presentation along an isomorphism of sequential diagrams.
The target coproduct cocone is supplied explicitly, so no `HasCoproduct` instance is needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit

open Limits.Sequential

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.DiagramIso

-- Work directly with the universal property: the corresponding upstream convenience
-- lemmas for explicit coproduct cocones still have unproved implementations.
set_option backward.isDefEq.respectTransparency false in
private theorem coproductMap_ι {C : Type u} [Category.{v} C] {F G : ℕ → C}
    (P : ColimitCocone (Discrete.functor F))
    (Q : ColimitCocone (Discrete.functor G)) (f : ∀ n, F n ⟶ G n) (n : ℕ) :
    P.cocone.ι.app ⟨n⟩ ≫ ColimitCocone.Discrete.map P Q f =
      f n ≫ Q.cocone.ι.app ⟨n⟩ := by
  exact P.isColimit.ι_map Q.cocone (Discrete.natTrans fun i ↦ f i.as) ⟨n⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coproductMap_id {C : Type u} [Category.{v} C] {F : ℕ → C}
    (P : ColimitCocone (Discrete.functor F)) :
    ColimitCocone.Discrete.map P P (fun n ↦ 𝟙 (F n)) = 𝟙 P.cocone.pt := by
  apply P.isColimit.hom_ext
  rintro ⟨n⟩
  rw [coproductMap_ι, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem coproductMap_comp {C : Type u} [Category.{v} C] {F G H : ℕ → C}
    (P : ColimitCocone (Discrete.functor F))
    (Q : ColimitCocone (Discrete.functor G))
    (R : ColimitCocone (Discrete.functor H))
    (f : ∀ n, F n ⟶ G n) (g : ∀ n, G n ⟶ H n) :
    ColimitCocone.Discrete.map P Q f ≫ ColimitCocone.Discrete.map Q R g =
      ColimitCocone.Discrete.map P R (fun n ↦ f n ≫ g n) := by
  apply P.isColimit.hom_ext
  rintro ⟨n⟩
  rw [← Category.assoc, coproductMap_ι, Category.assoc, coproductMap_ι,
    coproductMap_ι, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem telescopeMap_ι {C : Type u} [Category.{v} C] [Preadditive C] (K : ℕ ⥤ C)
    (P : ColimitCocone (Discrete.functor K.obj)) (n : ℕ) :
    CoproductCocone.inclusion P n ≫ CoproductCocone.telescopeMap K P =
      CoproductCocone.inclusion P n - K.map (homOfLE (Nat.le_succ n)) ≫
        CoproductCocone.inclusion P (n + 1) := by
  exact P.isColimit.fac (Cofan.mk _ (fun i ↦
    CoproductCocone.inclusion P i - K.map (homOfLE (Nat.le_succ i)) ≫
      CoproductCocone.inclusion P (i + 1))) ⟨n⟩

set_option backward.isDefEq.respectTransparency false in
private theorem telescopeMap_naturality {C : Type u} [Category.{v} C] [Preadditive C]
    {K L : ℕ ⥤ C}
    (P : ColimitCocone (Discrete.functor K.obj))
    (Q : ColimitCocone (Discrete.functor L.obj)) (f : K ⟶ L) :
    CoproductCocone.telescopeMap K P ≫ ColimitCocone.Discrete.map P Q f.app =
      ColimitCocone.Discrete.map P Q f.app ≫ CoproductCocone.telescopeMap L Q := by
  have hmap (i : ℕ) :
      CoproductCocone.inclusion P i ≫ ColimitCocone.Discrete.map P Q f.app =
        f.app i ≫ CoproductCocone.inclusion Q i := coproductMap_ι P Q f.app i
  apply P.isColimit.hom_ext
  rintro ⟨n⟩
  calc
    CoproductCocone.inclusion P n ≫
        (CoproductCocone.telescopeMap K P ≫ ColimitCocone.Discrete.map P Q f.app) =
        (CoproductCocone.inclusion P n - K.map (homOfLE (Nat.le_succ n)) ≫
          CoproductCocone.inclusion P (n + 1)) ≫ ColimitCocone.Discrete.map P Q f.app := by
      rw [← Category.assoc, telescopeMap_ι]
    _ = f.app n ≫ (CoproductCocone.inclusion Q n - L.map (homOfLE (Nat.le_succ n)) ≫
        CoproductCocone.inclusion Q (n + 1)) := by
      rw [Preadditive.sub_comp, Category.assoc, hmap, hmap,
        Preadditive.comp_sub, ← Category.assoc, f.naturality, Category.assoc]
    _ = CoproductCocone.inclusion P n ≫
        (ColimitCocone.Discrete.map P Q f.app ≫ CoproductCocone.telescopeMap L Q) := by
      rw [← Category.assoc, hmap, Category.assoc, telescopeMap_ι]

/-- The coproduct-to-cocone map after transporting a presentation to an isomorphic sequential
diagram with an explicitly supplied target coproduct cocone. -/
def toCocone {K L : ℕ ⥤ D} {X : D} (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) : Q.cocone.pt ⟶ X :=
  ColimitCocone.Discrete.map Q P.coproduct e.inv.app ≫ P.toCocone

/-- The connecting morphism after transporting a presentation to an isomorphic sequential
diagram with an explicitly supplied target coproduct cocone. -/
def connecting {K L : ℕ ⥤ D} {X : D} (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) : X ⟶ Q.cocone.pt⟦(1 : ℤ)⟧ :=
  P.connecting ≫ (ColimitCocone.Discrete.map P.coproduct Q e.hom.app)⟦(1 : ℤ)⟧'

/-- Transporting a presentation along a diagram isomorphism and an explicitly supplied target
coproduct cocone preserves distinguishedness of the telescope triangle. -/
@[stacks 090Z]
theorem distinguished {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) :
    Triangle.mk (CoproductCocone.telescopeMap L Q)
      (toCocone P e Q) (connecting P e Q) ∈ distTriang D := by
  let a : P.coproduct.cocone.pt ≅ Q.cocone.pt :=
    ColimitCocone.mapIso P.coproduct Q (Discrete.natIso fun i ↦ e.app i.as)
  have ha : a.hom = ColimitCocone.Discrete.map P.coproduct Q e.hom.app := rfl
  have hi : a.inv = ColimitCocone.Discrete.map Q P.coproduct e.inv.app := rfl
  refine (distinguished_iff_of_iso (Triangle.isoMk P.triangle
    (Triangle.mk (CoproductCocone.telescopeMap L Q) (toCocone P e Q)
      (connecting P e Q)) a a (CategoryTheory.Iso.refl X) ?_ ?_ ?_)).mp P.distinguished
  · change CoproductCocone.telescopeMap K P.coproduct ≫ a.hom =
      a.hom ≫ CoproductCocone.telescopeMap L Q
    rw [ha]
    exact telescopeMap_naturality P.coproduct Q e.hom
  · change P.toCocone ≫ 𝟙 X = a.hom ≫
      (ColimitCocone.Discrete.map Q P.coproduct e.inv.app ≫ P.toCocone)
    rw [← hi]
    simp only [← Category.assoc, a.hom_inv_id, Category.id_comp, Category.comp_id]
  · change P.connecting ≫ a.hom⟦(1 : ℤ)⟧' = 𝟙 X ≫
      (P.connecting ≫ (ColimitCocone.Discrete.map P.coproduct Q e.hom.app)⟦(1 : ℤ)⟧')
    rw [ha, Category.id_comp]

end Presentation.DiagramIso

/-- Transport a telescope presentation along an isomorphism of sequential diagrams, using an
explicitly supplied coproduct cocone for the target diagram. -/
@[stacks 090Z]
def Presentation.ofDiagramIso {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) : Presentation L X where
  coproduct := Q
  toCocone := DiagramIso.toCocone P e Q
  connecting := DiagramIso.connecting P e Q
  distinguished := DiagramIso.distinguished P e Q

/-- Diagram transport stores the explicitly supplied target coproduct cocone. -/
@[simp]
theorem Presentation.ofDiagramIso.coproduct {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) :
    (P.ofDiagramIso e Q).coproduct = Q := rfl

/-- The coproduct-to-cocone map after diagram transport uses the reverse explicit coproduct
map. -/
@[simp]
theorem Presentation.ofDiagramIso.toCocone {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) :
    (P.ofDiagramIso e Q).toCocone =
      ColimitCocone.Discrete.map Q P.coproduct e.inv.app ≫ P.toCocone := rfl

/-- The connecting map after diagram transport uses the forward shifted explicit coproduct
map. -/
@[simp]
theorem Presentation.ofDiagramIso.connecting {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) :
    (P.ofDiagramIso e Q).connecting =
      P.connecting ≫ (ColimitCocone.Discrete.map P.coproduct Q e.hom.app)⟦(1 : ℤ)⟧' := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every stage map after diagram transport is the original stage map precomposed with the
inverse component of the diagram isomorphism. -/
@[simp, reassoc]
theorem Presentation.ofDiagramIso.ι {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) (n : ℕ) :
    (P.ofDiagramIso e Q).ι n = e.inv.app n ≫ P.ι n := by
  change Q.cocone.ι.app ⟨n⟩ ≫
    (ColimitCocone.Discrete.map Q P.coproduct e.inv.app ≫ P.toCocone) =
      e.inv.app n ≫ (P.coproduct.cocone.ι.app ⟨n⟩ ≫ P.toCocone)
  rw [← Category.assoc, DiagramIso.coproductMap_ι, Category.assoc]

/-- The cocone legs after diagram transport are precomposed with the inverse components of the
diagram isomorphism. -/
@[simp, reassoc]
theorem Presentation.ofDiagramIso.cocone_ι_app {K L : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) (n : ℕ) :
    (P.ofDiagramIso e Q).cocone.ι.app n =
      e.inv.app n ≫ P.cocone.ι.app n := by
  exact Presentation.ofDiagramIso.ι P e Q n

set_option backward.isDefEq.respectTransparency false in
/-- Transporting a presentation along the identity diagram isomorphism and retaining its
explicit coproduct cocone recovers the original presentation. -/
@[simp]
theorem Presentation.ofDiagramIso.refl {K : ℕ ⥤ D} {X : D}
    (P : Presentation K X) :
    P.ofDiagramIso (CategoryTheory.Iso.refl K) P.coproduct = P := by
  cases P with
  | mk S t c ht =>
    have hm : ColimitCocone.Discrete.map S S (𝟙 K : K ⟶ K).app = 𝟙 S.cocone.pt :=
      DiagramIso.coproductMap_id S
    simp only [Presentation.ofDiagramIso, DiagramIso.toCocone, DiagramIso.connecting,
      Iso.refl_hom, Iso.refl_inv, hm, Category.id_comp, Functor.map_id, Category.comp_id]

/-- Successive diagram transports with explicit intermediate and target coproduct cocones
agree with transport along the composite diagram isomorphism. -/
@[simp]
theorem Presentation.ofDiagramIso.trans {K L M : ℕ ⥤ D} {X : D}
    (P : Presentation K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) (f : L ≅ M)
    (R : ColimitCocone (Discrete.functor M.obj)) :
    (P.ofDiagramIso e Q).ofDiagramIso f R =
      P.ofDiagramIso (e ≪≫ f) R := by
  unfold Presentation.ofDiagramIso
  dsimp only [DiagramIso.toCocone, DiagramIso.connecting]
  congr 1
  · rw [← Category.assoc, DiagramIso.coproductMap_comp]
    rfl
  · rw [Category.assoc, ← Functor.map_comp, DiagramIso.coproductMap_comp]
    rfl

namespace Presentation.DiagramIso.Selected

/-- Transport a presentation along a diagram isomorphism using the coproduct cocone selected
by the target `HasCoproduct` instance. -/
@[stacks 090Z]
def transport {K L : ℕ ⥤ D} [HasCoproduct L.obj] {X : D}
    (P : Presentation K X) (e : K ≅ L) : Presentation L X :=
  P.ofDiagramIso e (getColimitCocone (Discrete.functor L.obj))

/-- Selected diagram transport stores the coproduct cocone selected by the target instance. -/
@[simp]
theorem transport.coproduct {K L : ℕ ⥤ D} [HasCoproduct L.obj] {X : D}
    (P : Presentation K X) (e : K ≅ L) :
    (transport P e).coproduct = getColimitCocone (Discrete.functor L.obj) := rfl

/-- The coproduct-to-cocone map of selected diagram transport is induced by the inverse
diagram map. -/
@[simp]
theorem transport.toCocone {K L : ℕ ⥤ D} [HasCoproduct L.obj] {X : D}
    (P : Presentation K X) (e : K ≅ L) :
    (transport P e).toCocone =
      ColimitCocone.Discrete.map (getColimitCocone (Discrete.functor L.obj))
        P.coproduct e.inv.app ≫ P.toCocone := rfl

/-- The connecting map of selected diagram transport is induced by the forward diagram map. -/
@[simp]
theorem transport.connecting {K L : ℕ ⥤ D} [HasCoproduct L.obj] {X : D}
    (P : Presentation K X) (e : K ≅ L) :
    (transport P e).connecting =
      P.connecting ≫
        (ColimitCocone.Discrete.map P.coproduct
          (getColimitCocone (Discrete.functor L.obj)) e.hom.app)⟦(1 : ℤ)⟧' := rfl

/-- Every stage map of selected diagram transport is the original stage map precomposed with
the inverse component of the diagram isomorphism. -/
@[simp, reassoc]
theorem transport.ι {K L : ℕ ⥤ D} [HasCoproduct L.obj] {X : D}
    (P : Presentation K X) (e : K ≅ L) (n : ℕ) :
    (transport P e).ι n = e.inv.app n ≫ P.ι n := by
  exact Presentation.ofDiagramIso.ι P e _ n

/-- Successive selected diagram transports agree with selected transport along the composite
diagram isomorphism. -/
@[simp]
theorem transport.trans {K L M : ℕ ⥤ D}
    [HasCoproduct L.obj] [HasCoproduct M.obj] {X : D}
    (P : Presentation K X) (e : K ≅ L) (f : L ≅ M) :
    transport (transport P e) f = transport P (e ≪≫ f) := by
  exact Presentation.ofDiagramIso.trans P e _ f _

end Presentation.DiagramIso.Selected

namespace IsOf

namespace DiagramIso

/-- A homotopy-colimit predicate transports along a diagram isomorphism when a target
coproduct cocone is supplied explicitly. -/
@[stacks 0CRH]
theorem ofCoproduct {K L : ℕ ⥤ D} {X : D}
    (h : HomotopyColimit.IsOf K X) (e : K ≅ L)
    (Q : ColimitCocone (Discrete.functor L.obj)) :
    HomotopyColimit.IsOf L X := by
  obtain ⟨P⟩ := h.nonemptyPresentation
  exact (P.ofDiagramIso e Q).isOf

end DiagramIso

/-- The homotopy-colimit predicate is stable under an isomorphism of sequential diagrams. -/
@[stacks 0CRH]
theorem ofDiagramIso {K L : ℕ ⥤ D} {X : D}
    (h : HomotopyColimit.IsOf K X) (e : K ≅ L) :
    HomotopyColimit.IsOf L X := by
  obtain ⟨P⟩ := h.nonemptyPresentation
  let d : Discrete.functor K.obj ≅ Discrete.functor L.obj :=
    Discrete.natIso fun i ↦ e.app i.as
  let Q : ColimitCocone (Discrete.functor L.obj) :=
    ⟨(Cocone.precompose d.inv).obj P.coproduct.cocone,
      (IsColimit.precomposeInvEquiv d P.coproduct.cocone).symm P.coproduct.isColimit⟩
  exact (P.ofDiagramIso e Q).isOf

end IsOf

end CategoryTheory.HomotopyColimit
