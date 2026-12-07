module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.SmallSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedSite
public import ReasLib.CategoryTheory.Sites.Simplicial.SheafSystem
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # Small-coefficient total fppf sheafification -/

set_option backward.privateInPublic true

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialSites
open CategoryTheory.SimplicialObject
open AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

/-- A coded chart is inserted in the same degree as the object it covers. -/
private def totalChart (Y : sliceTotalSite U) (c : ChartCode Y.fiber.left) : sliceTotalSite U :=
  (Grothendieck.ι (sliceDiagram U) Y.base).obj (overChart Y.fiber c)

/-- The covering arrow of a coded chart has identity simplicial degree. -/
private def totalChartMap (Y : sliceTotalSite U) (c : ChartCode Y.fiber.left) :
    totalChart U Y c ⟶ Y :=
  (Grothendieck.ι (sliceDiagram U) Y.base).map (overChartMap Y.fiber c)

/-- The underlying covering morphism is the coded chart morphism. -/
private theorem totalChartMap_left (Y : sliceTotalSite U) (c : ChartCode Y.fiber.left) :
    (totalChartMap U Y c).fiber.left = (chart c).hom := by
  change (eqToHom _ ≫ overChartMap Y.fiber c).left = _
  rw [Over.comp_left, Over.eqToHom_left]
  change 𝟙 _ ≫ (chart c).hom = _
  exact Category.id_comp _

/-- A coded factorization gives the actual chart morphism over the degree map of a total arrow. -/
private def totalLiftMap {Y Z : sliceTotalSite U} (f : Y ⟶ Z)
    {d : ChartCode Y.fiber.left} {c : ChartCode Z.fiber.left}
    (l : Lift f.fiber.left d c) : totalChart U Y d ⟶ totalChart U Z c where
  base := f.base
  fiber := Over.homMk (liftMap (f := f.fiber.left) l) (by
    change liftMap (f := f.fiber.left) l ≫ ((chart c).hom ≫ Z.fiber.hom) =
      ((chart d).hom ≫ Y.fiber.hom) ≫ U.map f.base
    rw [← Category.assoc, liftMap_w, Category.assoc, Over.w f.fiber, Category.assoc]
    rfl)

/-- Underlying maps of total arrows compose without changing their carriers. -/
private theorem totalFiber_comp_left {Y Z W : sliceTotalSite U}
    (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).fiber.left = f.fiber.left ≫ g.fiber.left := by
  change (eqToHom _ ≫ (Over.map (U.map g.base)).map f.fiber ≫ g.fiber).left = _
  simp only [Over.comp_left, Over.eqToHom_left, Over.map_map_left,
    eqToHom_refl, Category.id_comp]
  change 𝟙 Y.fiber.left ≫ f.fiber.left ≫ g.fiber.left = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- A lifted chart morphism has the prescribed composite to the covered object. -/
private theorem totalLiftMap_w {Y Z : sliceTotalSite U} (f : Y ⟶ Z)
    {d : ChartCode Y.fiber.left} {c : ChartCode Z.fiber.left}
    (l : Lift f.fiber.left d c) :
    totalLiftMap U f l ≫ totalChartMap U Z c = totalChartMap U Y d ≫ f := by
  dsimp only [totalChart] at *
  apply Grothendieck.ext _ _ (by
    change f.base ≫ 𝟙 Z.base = 𝟙 Y.base ≫ f.base
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  apply Over.OverMorphism.ext
  change (eqToHom _ ≫ (totalLiftMap U f l ≫ totalChartMap U Z c).fiber).left = _
  rw [Over.comp_left, Over.eqToHom_left]
  change 𝟙 _ ≫ (totalLiftMap U f l ≫ totalChartMap U Z c).fiber.left = _
  rw [Category.id_comp]
  rw [totalFiber_comp_left, totalFiber_comp_left]
  rw [totalChartMap_left, totalChartMap_left]
  exact liftMap_w (S := S) (X := Z.fiber.left) (Y := Y.fiber.left)
    (f := f.fiber.left) (d := d) (c := c) l

/-- A matching family agrees on every common cone of its covering chart arrows. -/
private def TotalMatching (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u)
    {Y : sliceTotalSite U} (B : Cover Y.fiber.left) : Type u :=
  {s : ∀ c : B.val, P.obj (op (totalChart U Y c.val)) //
    ∀ (b c : B.val) (W : sliceTotalSite U)
      (f : W ⟶ totalChart U Y b.val) (g : W ⟶ totalChart U Y c.val),
      f ≫ totalChartMap U Y b.val = g ≫ totalChartMap U Y c.val →
        P.map f.op (s b) = P.map g.op (s c)}

/-- Agreement in total Plus means equality after a further covering refinement in the fixed degree. -/
private def totalPlusRel (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (Y : sliceTotalSite U)
    (s t : Σ B : Cover Y.fiber.left, TotalMatching U P B) : Prop :=
  ∃ D : Cover Y.fiber.left,
    (∀ d : D.val, ∃ b : s.1.val, Nonempty (Lift (𝟙 Y.fiber.left) d.val b.val)) ∧
    (∀ d : D.val, ∃ c : t.1.val, Nonempty (Lift (𝟙 Y.fiber.left) d.val c.val)) ∧
    ∀ (d : D.val) (b : s.1.val) (c : t.1.val)
      (l : Lift (𝟙 Y.fiber.left) d.val b.val) (k : Lift (𝟙 Y.fiber.left) d.val c.val),
      P.map ((Grothendieck.ι (sliceDiagram U) Y.base).map
        (overLiftMap (𝟙 Y.fiber) l)).op (s.2.val b) =
        P.map ((Grothendieck.ι (sliceDiagram U) Y.base).map
          (overLiftMap (𝟙 Y.fiber) k)).op (t.2.val c)

/-- All qualifying lifts determine one restriction value, independently of the lift. -/
private theorem totalRestrictionValue_existsUnique (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u)
    {Y Z : sliceTotalSite U} (f : Y ⟶ Z) {B : Cover Z.fiber.left}
    (s : TotalMatching U P B) (d : (pullbackCover f.fiber.left B).val) :
    ∃! x : P.obj (op (totalChart U Y d.val)),
      ∀ (b : B.val) (l : Lift f.fiber.left d.val b.val),
        P.map (totalLiftMap U f l).op (s.val b) = x := by
  obtain ⟨b, ⟨l⟩⟩ := d.property
  refine ⟨P.map (totalLiftMap U f l).op (s.val b), ?_, ?_⟩
  · intro c k
    apply s.property c b _ (totalLiftMap U f k) (totalLiftMap U f l)
    rw [totalLiftMap_w, totalLiftMap_w]
  · intro x hx
    exact (hx b l).symm

/-- The restriction value is extracted from its proved unique characterization. -/
private def totalRestrictionValue (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u)
    {Y Z : sliceTotalSite U} (f : Y ⟶ Z) {B : Cover Z.fiber.left}
    (s : TotalMatching U P B) (d : (pullbackCover f.fiber.left B).val) :
    P.obj (op (totalChart U Y d.val)) :=
  (totalRestrictionValue_existsUnique U P f s d).choose

/-- Restriction of a matching family uses all coded factorizations of the total arrow. -/
private def totalRestrictMatching (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u)
    {Y Z : sliceTotalSite U} (f : Y ⟶ Z) {B : Cover Z.fiber.left}
    (s : TotalMatching U P B) : TotalMatching U P (pullbackCover f.fiber.left B) :=
  ⟨totalRestrictionValue U P f s, by
    intro d e W g h w
    obtain ⟨b, ⟨l⟩⟩ := d.property
    obtain ⟨c, ⟨k⟩⟩ := e.property
    dsimp only [totalRestrictionValue]
    rw [← (totalRestrictionValue_existsUnique U P f s d).choose_spec.1 b l,
      ← (totalRestrictionValue_existsUnique U P f s e).choose_spec.1 c k]
    simp only [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]
    apply s.property b c
    simp only [Category.assoc, totalLiftMap_w]
    rw [← Category.assoc, w, Category.assoc]⟩

/-- Pullback acts on the disjoint union of matching families over all small covers. -/
private def totalRestrictRepresentative (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u)
    {V W : sliceTotalSite U} (f : V ⟶ W) (s : Σ B : Cover W.fiber.left, TotalMatching U P B) :
    Σ B : Cover V.fiber.left, TotalMatching U P B :=
  ⟨pullbackCover f.fiber.left s.1, totalRestrictMatching U P f s.2⟩

/-- A presheaf morphism acts on total matching families by its component maps. -/
private def totalMapMatching {P Q : (sliceTotalSite U)ᵒᵖ ⥤ Type u} (α : P ⟶ Q)
    {V : sliceTotalSite U} {B : Cover V.fiber.left} (s : TotalMatching U P B) : TotalMatching U Q B :=
  ⟨fun c ↦ α.app _ (s.val c), by
    intro b c W f g w
    exact (ConcreteCategory.congr_hom (α.naturality f.op) (s.val b)).symm.trans
      ((congrArg (α.app _) (s.property b c W f g w)).trans
        (ConcreteCategory.congr_hom (α.naturality g.op) (s.val c)))⟩

/-- A total section restricts to every coded chart in its degree. -/
private def totalUnitRepresentative (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U)
    (x : P.obj (op V)) : Σ B : Cover V.fiber.left, TotalMatching U P B :=
  ⟨allCharts V.fiber.left, ⟨fun c ↦ P.map (totalChartMap U V c.val).op x, by
    intro b c W f g w
    simp only [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, w]⟩⟩

/-- Refinement equivalence is compatible with restriction, presheaf morphisms, and the section unit. -/
private abbrev TotalPlusLaws : Prop :=
    (∀ (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U), Equivalence (totalPlusRel U P V)) ∧
    (∀ (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) {V W : sliceTotalSite U} (f : V ⟶ W)
      (s t : Σ B : Cover W.fiber.left, TotalMatching U P B), totalPlusRel U P W s t →
        totalPlusRel U P V (totalRestrictRepresentative U P f s) (totalRestrictRepresentative U P f t)) ∧
    (∀ (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U) (s : Σ B : Cover V.fiber.left, TotalMatching U P B),
      totalPlusRel U P V (totalRestrictRepresentative U P (𝟙 V) s) s) ∧
    (∀ (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) {V W Z : sliceTotalSite U} (f : V ⟶ W) (g : W ⟶ Z)
      (s : Σ B : Cover Z.fiber.left, TotalMatching U P B),
      totalPlusRel U P V (totalRestrictRepresentative U P (f ≫ g) s)
        (totalRestrictRepresentative U P f (totalRestrictRepresentative U P g s))) ∧
    (∀ {P Q : (sliceTotalSite U)ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (V : sliceTotalSite U)
      (s t : Σ B : Cover V.fiber.left, TotalMatching U P B), totalPlusRel U P V s t →
        totalPlusRel U Q V ⟨s.1, totalMapMatching U α s.2⟩ ⟨t.1, totalMapMatching U α t.2⟩) ∧
    (∀ (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) {V W : sliceTotalSite U} (f : V ⟶ W) (x : P.obj (op W)),
      totalPlusRel U P V (totalRestrictRepresentative U P f (totalUnitRepresentative U P W x))
        (totalUnitRepresentative U P V (P.map f.op x)))


/-- The quotient of small matching families by agreement on a covering refinement. -/
private def TotalPlus (h : TotalPlusLaws U) (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U) : Type u :=
  Quotient ⟨totalPlusRel U P V, h.1 P V⟩

/-- Restriction in the matching-family quotient is induced by all-factorization pullback. -/
private def totalPlusRestriction (h : TotalPlusLaws U) (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) {V W : sliceTotalSite U}
    (f : V ⟶ W) : TotalPlus U h P W → TotalPlus U h P V :=
  Quotient.map (totalRestrictRepresentative U P f) (h.2.1 P f)

/-- The matching-family quotient is a presheaf with values in the original universe. -/
private def totalPlusObj (h : TotalPlusLaws U) (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) : (sliceTotalSite U)ᵒᵖ ⥤ Type u where
  obj V := TotalPlus U h P V.unop
  map f := ↾(totalPlusRestriction U h P f.unop)
  map_id V := by
    ext x
    refine Quotient.inductionOn x ?_
    intro s
    exact Quotient.sound (h.2.2.1 P V.unop s)
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x ?_
    intro s
    exact Quotient.sound (h.2.2.2.1 P g.unop f.unop s)

/-- The unit sends a section to its restrictions on every affine chart. -/
private def totalToPlus (h : TotalPlusLaws U) (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) : P ⟶ totalPlusObj U h P where
  app V := ↾fun x ↦ Quotient.mk _ (totalUnitRepresentative U P V.unop x)
  naturality {V W} f := by
    ext x
    exact (Quotient.sound (h.2.2.2.2.2 P f.unop x)).symm

/-- A presheaf morphism acts on the matching-family quotient by its component maps. -/
private def totalPlusMap (h : TotalPlusLaws U) {P Q : (sliceTotalSite U)ᵒᵖ ⥤ Type u} (α : P ⟶ Q) : totalPlusObj U h P ⟶ totalPlusObj U h Q where
  app V := ↾(Quotient.map (fun s ↦ ⟨s.1, totalMapMatching U α s.2⟩)
    (h.2.2.2.2.1 α V.unop))
  naturality {V W} f := by
    ext x
    refine Quotient.inductionOn x ?_
    intro s
    apply congrArg (Quotient.mk _)
    apply congrArg (Sigma.mk (pullbackCover f.unop.fiber.left s.1))
    apply Subtype.ext
    funext d
    obtain ⟨b, ⟨l⟩⟩ := d.property
    change α.app _ (totalRestrictionValue U P f.unop s.2 d) =
      totalRestrictionValue U Q f.unop (totalMapMatching U α s.2) d
    dsimp only [totalRestrictionValue]
    rw [← (totalRestrictionValue_existsUnique U P f.unop s.2 d).choose_spec.1 b l,
      ← (totalRestrictionValue_existsUnique U Q f.unop (totalMapMatching U α s.2) d).choose_spec.1 b l]
    exact ConcreteCategory.congr_hom (α.naturality (totalLiftMap U f.unop l).op) (s.2.val b)

/-- Taking matching-family quotients is functorial in the presheaf. -/
private def totalPlusFunctor (h : TotalPlusLaws U) : ((sliceTotalSite U)ᵒᵖ ⥤ Type u) ⥤ ((sliceTotalSite U)ᵒᵖ ⥤ Type u) where
  obj := totalPlusObj U h
  map := totalPlusMap U h
  map_id P := by
    ext V x
    refine Quotient.inductionOn x ?_
    intro s
    rfl
  map_comp α β := by
    ext V x
    refine Quotient.inductionOn x ?_
    intro s
    rfl

/-- The coded chart family covers in the total topology. -/
private abbrev TotalChartCoverLaw : Prop :=
  ∀ (V : sliceTotalSite U) (B : Cover V.fiber.left),
    Sieve.ofArrows (fun c : B.val ↦ totalChart U V c.val)
      (fun c ↦ totalChartMap U V c.val) ∈ sliceTotalTopology (fppfTopology S) U V

/-- The fixed-degree matching-family quotient is functorial, and its double application is a sheaf. -/
theorem totalFppfPlus_laws : TotalPlusLaws U ∧
    (∀ (h : TotalPlusLaws U) (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u),
      Presheaf.IsSheaf (sliceTotalTopology (fppfTopology S) U)
        (totalPlusObj U h (totalPlusObj U h P))) ∧ TotalChartCoverLaw U := by
  sorry

/-- The total fppf sheafification has the explicit twofold matching-family quotient as its presheaf. -/
def totalFppfSheafification :
    ((sliceTotalSite U)ᵒᵖ ⥤ Type u) ⥤ Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u) where
  obj P := ⟨totalPlusObj U (totalFppfPlus_laws U).1
    (totalPlusObj U (totalFppfPlus_laws U).1 P),
      (totalFppfPlus_laws U).2.1 _ P⟩
  map α := ObjectProperty.homMk
    (totalPlusMap U (totalFppfPlus_laws U).1 (totalPlusMap U (totalFppfPlus_laws U).1 α))
  map_id P := by
    apply ObjectProperty.hom_ext
    exact (totalPlusFunctor U (totalFppfPlus_laws U).1 ⋙
      totalPlusFunctor U (totalFppfPlus_laws U).1).map_id P
  map_comp α β := by
    apply ObjectProperty.hom_ext
    exact (totalPlusFunctor U (totalFppfPlus_laws U).1 ⋙
      totalPlusFunctor U (totalFppfPlus_laws U).1).map_comp α β

/-- The totalFppfSheafification U unit is the composite of the two restriction-family units. -/
def totalFppfSheafificationUnit (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) :
    P ⟶ ((totalFppfSheafification U).obj P).obj :=
  totalToPlus U (totalFppfPlus_laws U).1 P ≫ totalToPlus U (totalFppfPlus_laws U).1 (totalPlusObj U (totalFppfPlus_laws U).1 P)

/-- Amalgamate a matching family after applying a presheaf morphism to a sheaf. -/
private def totalAmalgamateMatching {P : (sliceTotalSite U)ᵒᵖ ⥤ Type u}
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) (α : P ⟶ F.obj)
    {V : sliceTotalSite U} {B : Cover V.fiber.left} (s : TotalMatching U P B) : F.obj.obj (op V) :=
  (F.property.amalgamateOfArrows (fun c : B.val ↦ totalChartMap U V c.val)
    ((totalFppfPlus_laws U).2.2 V B)
    (fun c ↦ (↾fun _ : PUnit.{u + 1} ↦ α.app _ (s.val c)))
    (by
      intro W b c f g h
      ext x
      have e := s.property b c W f g h
      exact (ConcreteCategory.congr_hom (α.naturality f.op) (s.val b)).symm.trans
        ((congrArg (α.app _) e).trans
          (ConcreteCategory.congr_hom (α.naturality g.op) (s.val c))))) PUnit.unit

/-- Unique amalgamation is independent of refinement and commutes with restriction. -/
private def TotalGluingLaws : Prop :=
  (∀ {P : (sliceTotalSite U)ᵒᵖ ⥤ Type u} (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : P ⟶ F.obj) (V : sliceTotalSite U) (s t : Σ B : Cover V.fiber.left, TotalMatching U P B),
    totalPlusRel U P V s t → totalAmalgamateMatching U F α s.2 = totalAmalgamateMatching U F α t.2) ∧
  (∀ {P : (sliceTotalSite U)ᵒᵖ ⥤ Type u} (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : P ⟶ F.obj) {V W : sliceTotalSite U} (f : V ⟶ W)
    (s : Σ B : Cover W.fiber.left, TotalMatching U P B),
    totalAmalgamateMatching U F α (totalRestrictRepresentative U P f s).2 =
      F.obj.map f.op (totalAmalgamateMatching U F α s.2))

/-- Extension to the matching-family quotient uses the target sheaf's unique amalgamation. -/
private def totalPlusLift (h : TotalGluingLaws U) {P : (sliceTotalSite U)ᵒᵖ ⥤ Type u}
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) (α : P ⟶ F.obj) : totalPlusObj U (totalFppfPlus_laws U).1 P ⟶ F.obj where
  app V := ↾(Quotient.lift (fun s ↦ totalAmalgamateMatching U F α s.2) (h.1 F α V.unop))
  naturality {V W} f := by
    ext x
    refine Quotient.inductionOn x ?_
    intro s
    exact h.2 F α f.unop s

/-- A map from a presheaf to a sheaf extends by amalgamating the two successive matching families. -/
private def totalFppfSheafificationHomInv (h : TotalGluingLaws U)
    (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : P ⟶ F.obj) : (totalFppfSheafification U).obj P ⟶ F :=
  ObjectProperty.homMk (totalPlusLift U h F (totalPlusLift U h F α))

/-- Restriction along the twofold matching-family unit gives the forward adjunction map. -/
private def totalFppfSheafificationHomTo (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u)
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)) (α : (totalFppfSheafification U).obj P ⟶ F) : P ⟶ F.obj :=
  totalFppfSheafificationUnit U P ≫ α.hom

/-- Two successive unique amalgamations give the natural Hom equivalence of totalFppfSheafification U. -/
theorem totalFppfSheafification_adjunction_laws :
    TotalGluingLaws U ∧ ∀ h : TotalGluingLaws U,
    (∀ (P : (sliceTotalSite U)ᵒᵖ ⥤ Type u) (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)),
      Function.LeftInverse (totalFppfSheafificationHomInv U h P F) (totalFppfSheafificationHomTo U P F) ∧
      Function.RightInverse (totalFppfSheafificationHomInv U h P F) (totalFppfSheafificationHomTo U P F)) ∧
    (∀ {P Q : (sliceTotalSite U)ᵒᵖ ⥤ Type u} {F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)}
      (α : P ⟶ Q) (β : Q ⟶ F.obj),
      totalFppfSheafificationHomInv U h P F (α ≫ β) =
        (totalFppfSheafification U).map α ≫ totalFppfSheafificationHomInv U h Q F β) ∧
    (∀ {P : (sliceTotalSite U)ᵒᵖ ⥤ Type u} {F G : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)}
      (α : (totalFppfSheafification U).obj P ⟶ F) (β : F ⟶ G),
      totalFppfSheafificationHomTo U P G (α ≫ β) = totalFppfSheafificationHomTo U P F α ≫ β.hom) := by
  sorry

/-- The adjunction uses the explicit unit and successive unique amalgamations. -/
def totalFppfSheafificationAdjunction : totalFppfSheafification U  ⊣ sheafToPresheaf (sliceTotalTopology (fppfTopology S) U) (Type u) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P F ↦
        { toFun := totalFppfSheafificationHomTo U P F
          invFun := totalFppfSheafificationHomInv U (totalFppfSheafification_adjunction_laws U ).1 P F
          left_inv := (((totalFppfSheafification_adjunction_laws U ).2
            (totalFppfSheafification_adjunction_laws U ).1).1 P F).1
          right_inv := (((totalFppfSheafification_adjunction_laws U ).2
            (totalFppfSheafification_adjunction_laws U ).1).1 P F).2 }
      homEquiv_naturality_left_symm := ((totalFppfSheafification_adjunction_laws U ).2
        (totalFppfSheafification_adjunction_laws U ).1).2.1
      homEquiv_naturality_right := ((totalFppfSheafification_adjunction_laws U ).2
        (totalFppfSheafification_adjunction_laws U ).1).2.2 }

/-- The twofold matching-family totalFppfSheafification U preserves finite limits. -/
theorem totalFppfSheafification_preservesFiniteLimits :
    PreservesFiniteLimits (totalFppfSheafification U ) := by
  sorry

end AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients

end
