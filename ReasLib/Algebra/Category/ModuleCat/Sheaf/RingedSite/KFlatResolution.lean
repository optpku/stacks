module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.RelativeKFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.BoundedAbove
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso

/-!
# K-flat resolutions on a ringed site

Complexes of modules over a commutative ring sheaf admit termwise epimorphic K-flat resolutions
with flat terms.  The final declaration connects this geometric existence theorem to the generic
localizer-resolution interface used by monoidal derived localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.KFlat

/-- Use the native additive reflector without imposing a site-size bound. -/
local instance coefficientChangeHasSheafify
    {A : Type*} [Category* A] {T : GrothendieckTopology A}
    [HasWeakSheafify T AddCommGrpCat.{z}] [T.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    HasSheafify T AddCommGrpCat.{z} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak T

/-- Pin native module homology before using the commutative presentation facade. -/
local instance coefficientChangeModuleHomology
    {A : Type*} [Category* A] {T : GrothendieckTopology A}
    (S : Sheaf T RingCat.{w}) [HasSheafify T AddCommGrpCat.{z}]
    [T.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    CategoryWithHomology (SheafOfModules.{z} S) := categoryWithHomology_of_abelian

local instance coefficientChangeSheafCoproducts
    {A : Type*} [Category* A] {T : GrothendieckTopology A}
    [HasWeakSheafify T AddCommGrpCat.{z}] :
    HasCountableCoproducts (Sheaf T AddCommGrpCat.{z}) := by
  letI : HasColimitsOfSize.{0, 0} (Sheaf T AddCommGrpCat.{z}) := inferInstance
  exact ⟨fun I _ ↦ HasColimitsOfSize.has_colimits_of_shape
    (C := Sheaf T AddCommGrpCat.{z}) (Discrete I)⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}
section Canonical

variable [UnivLE.{max u v, w}]

private theorem presheafAugmentation_epi
    (G : CochainComplex (PresheafOfModules.{w} (ringSheaf J O).obj) ℤ) (n : ℤ) :
    Epi ((PresheafOfModules.CellReplacement.augmentation G).f n) := by
  apply PresheafOfModules.epi_of_surjective
  intro U x
  let c : PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1) U :=
    { x := (G.d n (n + 1)).app U x
      y := 0
      dx := by
        change ((G.d n (n + 1) ≫ G.d (n + 1) ((n + 1) + 1)).app U) x = 0
        rw [G.d_comp_d]
        rfl
      dy := by simp }
  let y := (biprod.inr : _ ⟶
    PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1)).app U
        (ModuleCat.freeMk c)
  let c' : PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.stage G 1).augmentation n U :=
    { x := x
      y := y
      dx := by
        exact (PresheafOfModules.CellReplacement.augmentation_generator
          (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1) U c).symm
      dy := by
        dsimp [y, PresheafOfModules.CellReplacement.stage,
          PresheafOfModules.CellReplacement.Stage.next,
          PresheafOfModules.CellReplacement.nextComplex]
        rw [CochainComplex.of_d]
        change ((biprod.inr ≫
          PresheafOfModules.CellReplacement.nextDifferential
            (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1)).app U)
              (ModuleCat.freeMk c) = 0
        unfold PresheafOfModules.CellReplacement.nextDifferential
        rw [biprod.inr_desc]
        change ((biprod.inl :
          (PresheafOfModules.CellReplacement.seed G).complex.X ((n + 1) + 1) ⟶
          PresheafOfModules.CellReplacement.nextTerm
            (PresheafOfModules.CellReplacement.seed G).augmentation ((n + 1) + 1)).app U)
          ((PresheafOfModules.CellReplacement.evaluateY
            (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1)).app U
              (ModuleCat.freeMk c)) = 0
        dsimp only [PresheafOfModules.CellReplacement.evaluateY,
          PresheafOfModules.freeObjDesc]
        erw [ModuleCat.freeDesc_apply]
        exact map_zero _ }
  let z := (biprod.inr : _ ⟶
    PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.stage G 1).augmentation n).app U
        (ModuleCat.freeMk c')
  refine ⟨((colimit.ι (PresheafOfModules.CellReplacement.diagram G) 2).f n).app U z, ?_⟩
  have h := PresheafOfModules.CellReplacement.stage_augmentation G 2
  have hn := congrArg (fun f => (f.f n).app U) h
  have hx := ConcreteCategory.congr_hom hn z
  exact hx.trans (PresheafOfModules.CellReplacement.augmentation_generator
    (PresheafOfModules.CellReplacement.stage G 1).augmentation n U c')

private theorem additiveSheafify : HasSheafify J AddCommGrpCat.{w} := by
  have : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (CategoryTheory.forget AddCommGrpCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE (CategoryTheory.forget AddCommGrpCat.{w})
  infer_instance

private theorem augmentation_epi
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O) ℤ) (n : ℤ) :
    Epi ((SheafOfModules.CellReplacement.augmentation G).f n) := by
  have : Epi ((SheafOfModules.CellReplacement.presheafAugmentation G).f n) :=
    presheafAugmentation_epi (SheafOfModules.CellReplacement.underlying G) n
  change Epi (((PresheafOfModules.sheafificationAdjunction.{w}
    (𝟙 (ringSheaf J O).obj)).homEquiv _ _).symm _)
  rw [Adjunction.homEquiv_counit]
  have hmap : Epi ((PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).map
      ((SheafOfModules.CellReplacement.presheafAugmentation G).f n)) :=
    Functor.map_epi _ _
  have : IsIso (PresheafOfModules.sheafificationAdjunction.{w}
      (𝟙 (ringSheaf J O).obj)).counit := inferInstance
  have : IsIso ((PresheafOfModules.sheafificationAdjunction.{w}
      (𝟙 (ringSheaf J O).obj)).counit.app (G.X n)) := inferInstance
  apply (epi_comp_iff_of_isIso _ ((PresheafOfModules.sheafificationAdjunction.{w}
      (𝟙 (ringSheaf J O).obj)).counit.app (G.X n))).mpr
  exact hmap

/-- Every complex of modules on a ringed site admits a termwise epimorphic quasi-isomorphism
from a K-flat, termwise-flat complex. -/
@[stacks 06YS "termwise epimorphic K-flat resolution"]
theorem exists_termwiseEpi_resolution
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O) ℤ) :
    ∃ (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O) ℤ) (f : K ⟶ G),
      K.IsKFlat ∧ HomologicalComplex.IsTermwiseFlat K ∧ QuasiIso f ∧
        ∀ n : ℤ, Epi (f.f n) := by
  have := additiveSheafify (J := J)
  exact ⟨SheafOfModules.CellReplacement.model G,
    SheafOfModules.CellReplacement.augmentation G,
    CellReplacement.model_isKFlat G, CellReplacement.model_termwiseFlat G,
    SheafOfModules.CellReplacement.augmentation_quasiIso G, augmentation_epi G⟩

/-- Every complex of modules on a ringed site admits an epimorphic quasi-isomorphism from a
K-flat, termwise-flat complex. -/
theorem exists_epi_resolution
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O) ℤ) :
    ∃ (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O) ℤ) (f : K ⟶ G),
      K.IsKFlat ∧ HomologicalComplex.IsTermwiseFlat K ∧ QuasiIso f ∧ Epi f := by
  obtain ⟨K, f, hK, hflat, hq, hepi⟩ := exists_termwiseEpi_resolution G
  exact ⟨K, f, hK, hflat, hq, HomologicalComplex.epi_of_epi_f f hepi⟩

/-- Modules on a ringed site have resolutions by K-flat complexes with flat terms, in the
canonical localizer-morphism sense.  Unlike the coarser `KFlat.HasResolutions` instance, this
owner retains the termwise-flat condition needed by pullback arguments. -/
@[stacks 06YS "K-flat termwise-flat resolutions"]
theorem termwiseFlatHasResolutions :
    HomotopyCategory.KFlat.TermwiseFlat.HasResolutions
      (ringedSiteModuleCategory.{u, v, w, w} J O) := by
  intro X
  obtain ⟨G, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨K, f, hK, hflat, hq, hepi⟩ := exists_termwiseEpi_resolution (O := O) G
  refine ⟨{ X₁ := ⟨(HomotopyCategory.quotient _ _).obj K, ⟨hK, hflat⟩⟩
            w := (HomotopyCategory.quotient _ _).map f
            hw := ?_ }⟩
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mpr hq

/-- Modules on a ringed site have K-flat resolutions in the canonical localizer sense. -/
@[stacks 0FPB "ringed-site K-flat resolutions"]
instance hasResolutions :
    HomotopyCategory.KFlat.HasResolutions
      (ringedSiteModuleCategory.{u, v, w, w} J O) := by
  intro X
  obtain ⟨r⟩ := termwiseFlatHasResolutions (O := O) X
  exact ⟨{ X₁ := ⟨r.X₁.obj, r.X₁.property.1⟩, w := r.w, hw := r.hw }⟩

end Canonical

/-! The displayed cell replacement itself is available for arbitrary (possibly
noncommutative) ring sheaves.  The K-flat assertions above deliberately remain
on the commutative owner; these declarations expose the actual data without
turning a relative-flat statement into an ordinary K-flat one. -/
section GeneralRing

variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}]
variable [CategoryWithHomology (SheafOfModules.{w} R)]

/-- The canonical RingCat-valued cell replacement on a ringed site. -/
def actualCellReplacement
    (G : CochainComplex (SheafOfModules.{w} R) ℤ) :
    CochainComplex (SheafOfModules.{w} R) ℤ :=
  SheafOfModules.CellReplacement.model G

/-- The canonical augmentation of the RingCat-valued cell replacement. -/
def actualCellAugmentation
    (G : CochainComplex (SheafOfModules.{w} R) ℤ) :
    actualCellReplacement G ⟶ G :=
  SheafOfModules.CellReplacement.augmentation G

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The actual RingCat cell augmentation is a quasi-isomorphism. -/
theorem actualCellAugmentation_quasiIso
    (G : CochainComplex (SheafOfModules.{w} R) ℤ) :
    QuasiIso (actualCellAugmentation G) :=
  SheafOfModules.CellReplacement.augmentation_quasiIso G

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [CategoryWithHomology (SheafOfModules.{w} R)] in
/-- Each term of the actual RingCat model is relatively flat by its free-cell
construction. This termwise assertion does not assert K-flatness of the complex. -/
theorem actualCellReplacement_isRelativelyFlat
    (G : CochainComplex (SheafOfModules.{w} R) ℤ) (n : ℤ) :
    SheafOfModules.RingedSite.Tensor.Relative.IsRelativelyFlat R
      ((actualCellReplacement G).X n) :=
  SheafOfModules.CellReplacement.model_isRelativelyFlat G n

end GeneralRing



/-! The carrier universe and the coefficient universe are independent.  In particular,
when `w ≤ z`, `max w z` is `z`; no successor-universe restriction is imposed. -/
section CoefficientLift

omit [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [coefficientLiftSize : UnivLE.{max u v, max w z}]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max w z} RingCat.{max w z})]

local instance coefficientLiftMonoidalCategory :
    MonoidalCategory (ringedSiteModuleCategory.{u, v, max w z, w} J O) :=
  Tensor.CoefficientChange.monoidalCategory O

/-- The actual coefficient extension used by the lifted resolution.  This is the
`ULift`-based equivalence on sheaves of modules, so its objects and maps retain
the original section carriers. -/
def coefficientLiftScalarExtension :
    SheafOfModules.{max w z} (ringSheaf.{u, v, w} J O) ⥤
      SheafOfModules.{max w z}
        (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J O)) :=
  (CoefficientLift.equivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O)).functor

/-- The inverse (restriction-of-scalars) functor for `coefficientLiftScalarExtension`. -/
def coefficientLiftScalarRestriction :
    SheafOfModules.{max w z}
        (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J O)) ⥤
      SheafOfModules.{max w z} (ringSheaf.{u, v, w} J O) :=
  (CoefficientLift.equivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O)).inverse

/-- Extension followed by restriction is identified by the explicit unit of the
coefficient equivalence. -/
def coefficientLiftScalarExtensionRestrictionIso :
    coefficientLiftScalarExtension (J := J) (O := O) ⋙
        coefficientLiftScalarRestriction (J := J) (O := O) ≅ 𝟭 _ :=
  (CoefficientLift.equivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O)).unitIso

/-- Restriction followed by extension is identified by the explicit counit of the
coefficient equivalence. -/
def coefficientLiftScalarRestrictionExtensionIso :
    coefficientLiftScalarRestriction (J := J) (O := O) ⋙
        coefficientLiftScalarExtension (J := J) (O := O) ≅ 𝟭 _ :=
  (CoefficientLift.equivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O)).counitIso

/-- Additivity of the transported tensor follows from additivity of coefficient change
and of the canonical tensor over the lifted ring. -/
theorem coefficientLiftMonoidalPreadditive :
    MonoidalPreadditive (ringedSiteModuleCategory.{u, v, max w z, w} J O) := by
  let E := CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)
  letI : MonoidalCategory
      (SheafOfModules.{max w z} (CoefficientLift.ring.{u, v, w, z}
        (ringSheaf.{u, v, w} J O))) :=
    moduleMonoidalCategory (CoefficientLift.commRing.{u, v, w, z} O)
  letI : MonoidalPreadditive
      (SheafOfModules.{max w z} (CoefficientLift.ring.{u, v, w, z}
        (ringSheaf.{u, v, w} J O))) :=
    monoidalPreadditive (O := CoefficientLift.commRing.{u, v, w, z} O)
  refine { whiskerLeft_zero := ?_
           zero_whiskerRight := ?_
           whiskerLeft_add := ?_
           add_whiskerRight := ?_ }
  · intro X Y Z
    change E.inverse.map (E.functor.obj X ◁ E.functor.map (0 : Y ⟶ Z)) = 0
    simp
  · intro X Y Z
    change E.inverse.map (E.functor.map (0 : Y ⟶ Z) ▷ E.functor.obj X) = 0
    simp
  · intro X Y Z f g
    change E.inverse.map (E.functor.obj X ◁ E.functor.map (f + g)) =
      E.inverse.map (E.functor.obj X ◁ E.functor.map f) +
        E.inverse.map (E.functor.obj X ◁ E.functor.map g)
    simp
  · intro X Y Z f g
    change E.inverse.map (E.functor.map (f + g) ▷ E.functor.obj X) =
      E.inverse.map (E.functor.map f ▷ E.functor.obj X) +
        E.inverse.map (E.functor.map g ▷ E.functor.obj X)
    simp

attribute [local instance] coefficientLiftMonoidalPreadditive

/-- The actual cell model, lowered along the coefficient equivalence. -/
def coefficientLiftModel
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ) :
    CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  E.inverse.obj (SheafOfModules.CellReplacement.model (E.functor.obj G))

/-! The map on the displayed replacement is part of the model data.  Keeping this
map explicit is useful when the replacement is transported through a pullback:
the map is the image of the canonical cell map under the same coefficient
equivalence used for the object. -/
def coefficientLiftModelMap
    {G H : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ}
    (a : G ⟶ H) : coefficientLiftModel G ⟶ coefficientLiftModel H :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  E.inverse.map (SheafOfModules.CellReplacement.modelMap (E.functor.map a))

/- This is a property of the displayed free-cell construction.  It is kept as
  a named proposition so that the concrete map above never obtains data from a
  choice of a replacement or of an isomorphism. -/
theorem coefficientLiftModelMap_quasiIso
    {G H : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ}
    (a : G ⟶ H) (ha : QuasiIso a) :
    QuasiIso (coefficientLiftModelMap a) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  let F := (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)).inverse
  letI := additiveSheafify.{u, v, max w z} (J := J)
  letI : QuasiIso a := ha
  letI : QuasiIso (E.functor.map a) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _
      (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)).functor
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso (E.functor.obj G)
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso (E.functor.obj H)
  letI : QuasiIso (SheafOfModules.CellReplacement.modelMap (E.functor.map a)) := by
    apply (quasiIso_iff_comp_right _
      (SheafOfModules.CellReplacement.augmentation (E.functor.obj H))).mp
    rw [SheafOfModules.CellReplacement.modelMap_augmentation]
    infer_instance
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ F

/-- The fixed cell augmentation followed by the inverse unit of coefficient change. -/
def coefficientLiftAugmentation
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ) :
    coefficientLiftModel G ⟶ G :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  E.inverse.map (SheafOfModules.CellReplacement.augmentation (E.functor.obj G)) ≫
    E.unitIso.inv.app G

/-- The replacement and augmentation are transported from the canonical cell
replacement over the lifted coefficient ring.  This equation exposes the
actual map used by `coefficientLiftAugmentation`. -/
theorem coefficientLiftAugmentation_transport
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ) :
    coefficientLiftAugmentation G =
      (CoefficientLift.complexEquivalence.{u, v, w, z}
        (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)).inverse.map
          (SheafOfModules.CellReplacement.augmentation
            ((CoefficientLift.complexEquivalence.{u, v, w, z}
              (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)).functor.obj G)) ≫
        (CoefficientLift.complexEquivalence.{u, v, w, z}
          (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)).unitIso.inv.app G := rfl

/-- Exact coefficient change and the unit identify this augmentation with the cell
quasi-isomorphism; this assertion concerns the displayed morphism, not an existence choice. -/
theorem coefficientLiftAugmentation_quasiIso
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ) :
    QuasiIso (coefficientLiftAugmentation G) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  let F := (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)).inverse
  have := additiveSheafify.{u, v, max w z} (J := J)
  letI : QuasiIso (SheafOfModules.CellReplacement.augmentation (E.functor.obj G)) :=
    SheafOfModules.CellReplacement.augmentation_quasiIso _
  have hmap : QuasiIso (E.inverse.map
      (SheafOfModules.CellReplacement.augmentation (E.functor.obj G))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ F
  change QuasiIso (E.inverse.map
    (SheafOfModules.CellReplacement.augmentation (E.functor.obj G)) ≫ E.unitIso.inv.app G)
  letI : IsIso (E.unitIso.inv.app G) := (E.unitIso.symm.app G).isIso_hom
  have hunit : QuasiIso (E.unitIso.inv.app G) := quasiIso_of_isIso _
  exact quasiIso_comp _ _ (hφ := hmap) (hφ' := hunit)

/-- The lowered cell augmentation is epimorphic in every degree. -/
theorem coefficientLiftAugmentation_epi
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ)
    (n : ℤ) : Epi ((coefficientLiftAugmentation G).f n) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  let F := (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)).inverse
  letI : Epi ((SheafOfModules.CellReplacement.augmentation (E.functor.obj G)).f n) :=
    augmentation_epi (O := CoefficientLift.commRing.{u, v, w, z} O) _ n
  letI : IsIso (E.unitIso.inv.app G) := (E.unitIso.symm.app G).isIso_hom
  have hmap : Epi (F.map ((SheafOfModules.CellReplacement.augmentation (E.functor.obj G)).f n)) :=
    Functor.map_epi F _
  change Epi (F.map ((SheafOfModules.CellReplacement.augmentation (E.functor.obj G)).f n) ≫
    (E.unitIso.inv.app G).f n)
  have hunit : Epi ((E.unitIso.inv.app G).f n) := by
    letI : IsIso ((E.unitIso.inv.app G).f n) :=
      ((HomologicalComplex.eval _ _ n).mapIso (E.unitIso.symm.app G)).isIso_hom
    exact IsIso.epi_of_iso _
  exact epi_comp' hmap hunit

include coefficientLiftSize in
set_option backward.isDefEq.respectTransparency false in
/-- K-flatness for the original standard tensor.  The tensor is identified with the
original-coefficient sheafified pointwise tensor by `monoidalTensorIso`, and with the lifted
canonical tensor by `sheafTensorIso`; `totalIso` compares their coproduct totalizations.
Exact coefficient change preserves and reflects acyclicity in these comparisons. -/
theorem coefficientLiftModel_isKFlat
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ) :
    (coefficientLiftModel G).IsKFlat := by
  let E := CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)
  let EC := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  let D := SheafOfModules.{max w z}
    (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J O))
  letI : MonoidalCategory D := moduleMonoidalCategory (CoefficientLift.commRing.{u, v, w, z} O)
  letI : MonoidalPreadditive D := monoidalPreadditive (O := CoefficientLift.commRing.{u, v, w, z} O)
  letI : HasColimitsOfSize.{0, 0} D := by dsimp only [D]; infer_instance
  letI : HasCountableCoproducts D :=
    ⟨fun I _ ↦ HasColimitsOfSize.has_colimits_of_shape (C := D) (Discrete I)⟩
  letI := additiveSheafify.{u, v, max w z} (J := J)
  intro M _ hM
  let K := coefficientLiftModel G
  let B := (((curriedTensor (ringedSiteModuleCategory.{u, v, max w z, w} J O)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M).obj K
  let B' := (((curriedTensor D).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj (EC.functor.obj M)).obj (EC.functor.obj K)
  let eB : ((E.functor.mapHomologicalComplex₂ (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj B) ≅ B' :=
    HomologicalComplex.Hom.isoOfComponents (fun p ↦
      HomologicalComplex.Hom.isoOfComponents
        (fun q ↦ E.counitIso.app (E.functor.obj (M.X p) ⊗ E.functor.obj (K.X q)))
        (by
          intro i j hij
          exact (E.counitIso.hom.naturality
            (E.functor.obj (M.X p) ◁ E.functor.map (K.d i j))).symm))
      (by
        intro i j hij
        ext q : 1
        exact (E.counitIso.hom.naturality
          (E.functor.map (M.d i j) ▷ E.functor.obj (K.X q))).symm)
  letI : ((E.functor.mapHomologicalComplex₂ (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj B).HasTotal (ComplexShape.up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso eB.symm (ComplexShape.up ℤ)
  let eT := (Tensor.CoefficientChange.totalIso.{u, v, w, z} O (ComplexShape.up ℤ) B).symm ≪≫
    HomologicalComplex₂.total.mapIso eB (ComplexShape.up ℤ) ≪≫
    ((curriedTensor D).map₂CochainComplex.obj (EC.functor.obj M)).mapIso
      (EC.counitIso.app (SheafOfModules.CellReplacement.model (EC.functor.obj G)))
  have hM' : (EC.functor.obj M).Acyclic := fun n ↦ (hM n).map E.functor
  have hK := CellReplacement.model_isKFlat.{max w z, u, v}
    (O := CoefficientLift.commRing.{u, v, w, z} O) (EC.functor.obj G)
  have hTensor : HomologicalComplex.HasTensor (EC.functor.obj M)
      (SheafOfModules.CellReplacement.model (EC.functor.obj G)) := inferInstance
  have hT := @hK (EC.functor.obj M) hTensor hM'
  have hET : (EC.functor.obj (HomologicalComplex.tensorObj M K)).Acyclic := by
    intro n
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    exact ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso eT).isZero_iff.mpr
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hT n))
  have hIET : (EC.inverse.obj (EC.functor.obj (HomologicalComplex.tensorObj M K))).Acyclic :=
    fun n ↦ (hET n).map E.inverse
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
    (EC.unitIso.app (HomologicalComplex.tensorObj M K))).isZero_iff.mpr
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hIET n))

include coefficientLiftSize in
/-- Flatness of every original-coefficient term, using the same explicit tensor comparisons
and exactness of the coefficient equivalence. -/
theorem coefficientLiftModel_isTermwiseFlat
    (G : CochainComplex (ringedSiteModuleCategory.{u, v, max w z, w} J O) ℤ) :
    HomologicalComplex.IsTermwiseFlat (coefficientLiftModel G) := by
  let E := CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J O)
  let EC := CoefficientLift.complexEquivalence.{u, v, w, z}
    (ringSheaf.{u, v, w} J O) (ComplexShape.up ℤ)
  let D := SheafOfModules.{max w z}
    (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J O))
  letI : MonoidalCategory D := moduleMonoidalCategory (CoefficientLift.commRing.{u, v, w, z} O)
  letI := additiveSheafify.{u, v, max w z} (J := J)
  intro n
  let N := (SheafOfModules.CellReplacement.model (EC.functor.obj G)).X n
  letI : CategoryTheory.MonoidalCategory.IsFlat N :=
    CellReplacement.model_termwiseFlat (O := CoefficientLift.commRing.{u, v, w, z} O)
      (EC.functor.obj G) n
  letI : CategoryTheory.MonoidalCategory.IsFlat (E.functor.obj (E.inverse.obj N)) :=
    CategoryTheory.MonoidalCategory.IsFlat.ofIso
      (inferInstance : CategoryTheory.MonoidalCategory.IsFlat N) (E.counitIso.app N).symm
  change CategoryTheory.MonoidalCategory.IsFlat (E.inverse.obj N)
  constructor
  change exactFunctor _ _ ((E.functor ⋙ tensorRight (E.functor.obj (E.inverse.obj N))) ⋙ E.inverse)
  rw [exactFunctor_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- Standard denominator covers, retaining both K-flatness and termwise flatness. -/
theorem termwiseFlatHasResolutionsOfCoefficientLift :
    HomotopyCategory.KFlat.TermwiseFlat.HasResolutions
      (ringedSiteModuleCategory.{u, v, max w z, w} J O) := by
  intro X
  obtain ⟨G, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  refine ⟨{ X₁ := ⟨(HomotopyCategory.quotient _ _).obj (coefficientLiftModel G),
              ⟨coefficientLiftModel_isKFlat G, coefficientLiftModel_isTermwiseFlat G⟩⟩
            w := (HomotopyCategory.quotient _ _).map (coefficientLiftAugmentation G)
            hw := ?_ }⟩
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
    (coefficientLiftAugmentation_quasiIso G)

/-- Standard K-flat denominator covers for independently large module carriers.
Kept named, so it does not compete with the existing same-universe instance. -/
theorem hasResolutionsOfCoefficientLift :
    HomotopyCategory.KFlat.HasResolutions
      (ringedSiteModuleCategory.{u, v, max w z, w} J O) := by
  intro X
  obtain ⟨r⟩ := termwiseFlatHasResolutionsOfCoefficientLift (O := O) X
  exact ⟨{ X₁ := ⟨r.X₁.obj, r.X₁.property.1⟩, w := r.w, hw := r.hw }⟩

end CoefficientLift

/-! The same coefficient transport is available for an arbitrary (possibly
noncommutative) ring sheaf. The relative certificates below use right-left tensor
with values in additive sheaves; ordinary monoidal K-flatness remains on the
commutative interface above. -/
section GeneralCoefficientLift

variable {R : Sheaf J RingCat.{w}}
variable [coefficientLiftSize : UnivLE.{max u v, max w z}]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The concrete data carried by a coefficient-lift replacement.  The fields
are maps, not witnesses extracted from a proposition; the compatibility laws
are stated separately so callers can use the data without inheriting an
unrelated global instance. -/
structure GeneralCoefficientLiftCellData
    (replacement : ∀ G : CochainComplex (SheafOfModules.{max w z} R) ℤ,
      CochainComplex (SheafOfModules.{max w z} R) ℤ) where
  map : ∀ {G H : CochainComplex (SheafOfModules.{max w z} R) ℤ}
    (a : G ⟶ H), (replacement G) ⟶ (replacement H)
  augmentation : ∀ G : CochainComplex (SheafOfModules.{max w z} R) ℤ,
    replacement G ⟶ G

def generalCoefficientLiftModel
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    CochainComplex (SheafOfModules.{max w z} R) ℤ :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  E.inverse.obj (SheafOfModules.CellReplacement.model (E.functor.obj G))

def generalCoefficientLiftModelMap
    {G H : CochainComplex (SheafOfModules.{max w z} R) ℤ} (a : G ⟶ H) :
    generalCoefficientLiftModel.{u, v, w, z} G ⟶ generalCoefficientLiftModel.{u, v, w, z} H :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  E.inverse.map (SheafOfModules.CellReplacement.modelMap (E.functor.map a))

def generalCoefficientLiftAugmentation
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    generalCoefficientLiftModel.{u, v, w, z} G ⟶ G :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  E.inverse.map (SheafOfModules.CellReplacement.augmentation (E.functor.obj G)) ≫
    E.unitIso.inv.app G

/-- The replacement package assembled from the displayed ULift equivalence. -/
def generalCoefficientLiftCellData :
    GeneralCoefficientLiftCellData (R := R) generalCoefficientLiftModel where
  map := generalCoefficientLiftModelMap
  augmentation := generalCoefficientLiftAugmentation

/-- The specified coefficient-lift replacement is functorial. -/
def generalCoefficientLiftFunctor :
    CochainComplex (SheafOfModules.{max w z} R) ℤ ⥤
      CochainComplex (SheafOfModules.{max w z} R) ℤ :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  E.functor ⋙ SheafOfModules.CellReplacement.functor ⋙ E.inverse

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] coefficientLiftSize in
@[simp]
theorem generalCoefficientLiftModelMap_id
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    generalCoefficientLiftModelMap (𝟙 G) = 𝟙 (generalCoefficientLiftModel.{u, v, w, z} G) :=
  (generalCoefficientLiftFunctor.{u, v, w, z} (R := R)).map_id G

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] coefficientLiftSize in
@[simp]
theorem generalCoefficientLiftModelMap_comp
    {G H K : CochainComplex (SheafOfModules.{max w z} R) ℤ}
    (a : G ⟶ H) (b : H ⟶ K) :
    generalCoefficientLiftModelMap (a ≫ b) =
      generalCoefficientLiftModelMap.{u, v, w, z} a ≫ generalCoefficientLiftModelMap b :=
  (generalCoefficientLiftFunctor.{u, v, w, z} (R := R)).map_comp a b

/-- The augmentation uses the cell augmentation and the inverse unit, in every component. -/
def generalCoefficientLiftAugmentationNatTrans :
    generalCoefficientLiftFunctor.{u, v, w, z} (R := R) ⟶
      𝟭 (CochainComplex (SheafOfModules.{max w z} R) ℤ) :=
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  Functor.whiskerLeft E.functor
    (Functor.whiskerRight SheafOfModules.CellReplacement.augmentationNatTrans E.inverse) ≫
      E.unitIso.inv

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] coefficientLiftSize in
@[reassoc]
theorem generalCoefficientLiftAugmentation_naturality
    {G H : CochainComplex (SheafOfModules.{max w z} R) ℤ} (a : G ⟶ H) :
    generalCoefficientLiftModelMap.{u, v, w, z} a ≫ generalCoefficientLiftAugmentation.{u, v, w, z} H =
      generalCoefficientLiftAugmentation.{u, v, w, z} G ≫ a :=
  (generalCoefficientLiftAugmentationNatTrans (R := R)).naturality a

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] coefficientLiftSize in
set_option backward.isDefEq.respectTransparency false in
/-- Exact additive sheafification suffices for the fixed lowered augmentation.
The hypothesis is explicit; no bound on the site universe is implicit in this variant. -/
theorem generalCoefficientLiftAugmentation_quasiIso_of_hasSheafify
    [HasSheafify J AddCommGrpCat.{max w z}]
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    QuasiIso (generalCoefficientLiftAugmentation.{u, v, w, z} G) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  let F := (CoefficientLift.equivalence.{u, v, w, z} R).inverse
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso (E.functor.obj G)
  have hmap : QuasiIso (E.inverse.map
      (SheafOfModules.CellReplacement.augmentation (E.functor.obj G))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ F
  letI : IsIso (E.unitIso.inv.app G) := (E.unitIso.symm.app G).isIso_hom
  have hunit : QuasiIso (E.unitIso.inv.app G) := quasiIso_of_isIso _
  exact quasiIso_comp _ _ (hφ := hmap) (hφ' := hunit)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] coefficientLiftSize in
/-- Naturality and the fixed quasi-isomorphic augmentations imply invariance on maps. -/
theorem generalCoefficientLiftModelMap_quasiIso_of_hasSheafify
    [HasSheafify J AddCommGrpCat.{max w z}]
    {G H : CochainComplex (SheafOfModules.{max w z} R) ℤ}
    (a : G ⟶ H) (ha : QuasiIso a) :
    QuasiIso (generalCoefficientLiftModelMap.{u, v, w, z} a) := by
  letI := generalCoefficientLiftAugmentation_quasiIso_of_hasSheafify.{u, v, w, z} H
  apply (quasiIso_iff_comp_right _ (generalCoefficientLiftAugmentation.{u, v, w, z} H)).mp
  rw [generalCoefficientLiftAugmentation_naturality]
  exact quasiIso_comp _ _
    (hφ := generalCoefficientLiftAugmentation_quasiIso_of_hasSheafify.{u, v, w, z} G) (hφ' := ha)

theorem generalCoefficientLiftModelMap_quasiIso
    {G H : CochainComplex (SheafOfModules.{max w z} R) ℤ}
    (a : G ⟶ H) (ha : QuasiIso a) :
    QuasiIso (generalCoefficientLiftModelMap.{u, v, w, z} a) := by
  letI : HasSheafify J AddCommGrpCat.{max w z} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak J
  exact generalCoefficientLiftModelMap_quasiIso_of_hasSheafify.{u, v, w, z} a ha

theorem generalCoefficientLiftAugmentation_quasiIso
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    QuasiIso (generalCoefficientLiftAugmentation.{u, v, w, z} G) := by
  letI : HasSheafify J AddCommGrpCat.{max w z} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak J
  exact generalCoefficientLiftAugmentation_quasiIso_of_hasSheafify.{u, v, w, z} G

end GeneralCoefficientLift

variable [UnivLE.{max u v, z}]

variable [Abelian (ringedSiteModuleCategory.{u, v, z, w} J O)]
variable [CategoryWithHomology (ringedSiteModuleCategory.{u, v, z, w} J O)]
variable [MonoidalCategory (ringedSiteModuleCategory.{u, v, z, w} J O)]
variable [MonoidalPreadditive (ringedSiteModuleCategory.{u, v, z, w} J O)]


namespace TermwiseFlat

private theorem countableCoproducts_exact :
    ∃ h : HasCountableCoproducts (ringedSiteModuleCategory.{u, v, z, w} J O),
      letI := h
      CountableAB4 (ringedSiteModuleCategory.{u, v, z, w} J O) := by
  letI : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (CategoryTheory.forget AddCommGrpCat.{z}) :=
    preservesFilteredColimitsOfSize_of_univLE (CategoryTheory.forget AddCommGrpCat.{z})
  letI : HasSheafify J AddCommGrpCat.{z} := inferInstance
  letI : Small.{z} C :=
    @Small.trans_univLE.{max u v, z, u} C (small_max.{v} C) inferInstance
  letI : LocallySmall.{z} C :=
    ⟨fun U V ↦ @Small.trans_univLE.{max u v, z, v} (U ⟶ V)
      (small_max.{u} (U ⟶ V)) inferInstance⟩
  letI : EssentiallySmall.{z} C := inferInstance
  letI : ∀ V : Cᵒᵖ,
      Small.{z} (StructuredArrow V (equivSmallModel C).inverse.op) :=
    fun _ ↦ inferInstance
  letI : ∀ V : Cᵒᵖ,
      HasLimitsOfShape (StructuredArrow V (equivSmallModel C).inverse.op)
        AddCommGrpCat.{z} := fun _ ↦ inferInstance
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{z} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall J
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{z} := AB5OfSize_of_univLE.{0, 0, z, z} _
  let F := PresheafOfModules.toPresheaf (ringSheaf J O).obj
  letI : F.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms F
  letI : ReflectsFiniteLimits F := reflectsFiniteLimits_of_reflectsIsomorphisms F
  letI : HasExactColimitsOfShape ℕ (PresheafOfModules.{z} (ringSheaf J O).obj) :=
    HasExactColimitsOfShape.domain_of_functor ℕ F
  letI : HasExactColimitsOfShape ℕ (ringedSiteModuleCategory.{u, v, z, w} J O) :=
    (PresheafOfModules.sheafificationAdjunction.{z}
      (𝟙 (ringSheaf J O).obj)).hasExactColimitsOfShape ℕ
  letI : HasCountableCoproducts (ringedSiteModuleCategory.{u, v, z, w} J O) :=
    ⟨fun _ _ ↦ inferInstance⟩
  exact ⟨inferInstance, CountableAB4.of_countableAB5 _⟩

/-- A bounded-above homotopy complex of modules with flat terms belongs to the canonical
subcategory of K-flat termwise-flat models. -/
@[stacks 06YQ "ringed-site bounded-above good models"]
theorem of_boundedAbove
    {K : HomotopyCategory (ringedSiteModuleCategory.{u, v, z, w} J O)
      (ComplexShape.up ℤ)}
    (hFlat : HomologicalComplex.IsTermwiseFlat K.as)
    (hbounded : CochainComplex.minus
      (ringedSiteModuleCategory.{u, v, z, w} J O) K.as) :
    HomotopyCategory.KFlat.termwiseFlat
      (ringedSiteModuleCategory.{u, v, z, w} J O) K := by
  obtain ⟨h, hExact⟩ := countableCoproducts_exact (J := J) (O := O)
  letI := h
  letI := hExact
  exact @HomotopyCategory.KFlat.TermwiseFlat.of_boundedAbove
    (ringedSiteModuleCategory.{u, v, z, w} J O)
    inferInstance (RingedSite.CommRingPresentation.moduleAbelian J O)
    inferInstance inferInstance h hExact K hFlat hbounded

end TermwiseFlat

end SheafOfModules.RingedSite.KFlat

namespace SheafOfModules.RingedSite.KFlat

open SheafOfModules.RingedSite.Noncommutative

attribute [local instance] coefficientChangeHasSheafify coefficientChangeModuleHomology
  coefficientChangeSheafCoproducts

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- Lifting the displayed lowered model recovers the original cell model through the counit. -/
def generalCoefficientLiftModelCoefficientIso
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    (CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.obj
        (generalCoefficientLiftModel.{u, v, w, z} G) ≅
      SheafOfModules.CellReplacement.model
        ((CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.obj G) :=
  (CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).counitIso.app _

/-- The model comparison uses the same coefficient transport on morphisms. -/
@[reassoc]
theorem generalCoefficientLiftModelCoefficientIso_naturality
    {G H : CochainComplex (SheafOfModules.{max w z} R) ℤ} (a : G ⟶ H) :
    (CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.map
        (generalCoefficientLiftModelMap.{u, v, w, z} a) ≫ (generalCoefficientLiftModelCoefficientIso.{u, v, w, z} H).hom =
      (generalCoefficientLiftModelCoefficientIso.{u, v, w, z} G).hom ≫
        SheafOfModules.CellReplacement.modelMap
          ((CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.map a) :=
  (CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).counitIso.hom.naturality _

/-- The coefficient comparison identifies the specified augmentation with the cell augmentation. -/
theorem generalCoefficientLiftAugmentation_coefficient
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    (CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.map
        (generalCoefficientLiftAugmentation.{u, v, w, z} G) =
      (generalCoefficientLiftModelCoefficientIso.{u, v, w, z} G).hom ≫
        SheafOfModules.CellReplacement.augmentation
          ((CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.obj G) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  change E.functor.map (E.inverse.map
    (SheafOfModules.CellReplacement.augmentation (E.functor.obj G)) ≫ E.unitIso.inv.app G) = _
  exact (E.functor.map_comp _ _).trans
    ((congrArg (fun f ↦ E.functor.map (E.inverse.map
      (SheafOfModules.CellReplacement.augmentation (E.functor.obj G))) ≫ f)
      (E.counit_app_functor G).symm).trans
        (E.counitIso.hom.naturality
          (SheafOfModules.CellReplacement.augmentation (E.functor.obj G))))

set_option backward.isDefEq.respectTransparency false in
/-- The unbounded right-left tensor total is compatible with the displayed coefficient change. -/
def generalCoefficientLiftTensorIso
    (M : CochainComplex (RightModule.{u, v, w, max w z} R) ℤ)
    (K : CochainComplex (LeftModule.{u, v, w, max w z} R) ℤ)
    [HomologicalComplex.HasMapBifunctor M K
      (Tensor.Relative.curried.{u, v, w, max w z} R) (ComplexShape.up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (((Tensor.Relative.CoefficientChange.rightEquivalence.{u, v, w, z} R).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M)
      ((CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.obj K)
      (Tensor.Relative.curried.{u, v, max w z, max w z} (CoefficientLift.ring.{u, v, w, z} R))
      (ComplexShape.up ℤ)] :
    HomologicalComplex.mapBifunctor M K (Tensor.Relative.curried.{u, v, w, max w z} R) (ComplexShape.up ℤ) ≅
      HomologicalComplex.mapBifunctor
        (((Tensor.Relative.CoefficientChange.rightEquivalence.{u, v, w, z} R).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)
        ((CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)).functor.obj K)
        (Tensor.Relative.curried.{u, v, max w z, max w z} (CoefficientLift.ring.{u, v, w, z} R)) (ComplexShape.up ℤ) := by
  let ER := (Tensor.Relative.CoefficientChange.rightEquivalence.{u, v, w, z} R).functor
  let EL := (CoefficientLift.equivalence.{u, v, w, z} R).functor
  let B := (((Tensor.Relative.curried.{u, v, w, max w z} R).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M).obj K
  let B' := (((Tensor.Relative.curried.{u, v, max w z, max w z} (CoefficientLift.ring.{u, v, w, z} R)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
      ((ER.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).obj
      ((EL.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  let S := Tensor.Relative.bifunctor.{u, v, w, max w z} R
  let T := Tensor.Relative.bifunctor.{u, v, max w z, max w z} (CoefficientLift.ring.{u, v, w, z} R)
  let e : B ≅ B' := HomologicalComplex.Hom.isoOfComponents (fun p ↦
    HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X p) (K.X q))
      (by
        intro i j hij
        change (Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X p) (K.X i)).hom ≫
            T.map (X := (ER.obj (M.X p), EL.obj (K.X i)))
              (Y := (ER.obj (M.X p), EL.obj (K.X j)))
                (𝟙 (ER.obj (M.X p)), EL.map (K.d i j)) =
          S.map (X := (M.X p, K.X i)) (Y := (M.X p, K.X j))
            (𝟙 (M.X p), K.d i j) ≫
              (Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X p) (K.X j)).hom
        have hn := Tensor.Relative.CoefficientChange.sheafIso_naturality.{u, v, w, z}
          R (M.X p) (K.X i) (M' := M.X p) (N' := K.X j) (𝟙 (M.X p)) (K.d i j)
        exact (congrArg (fun f : ER.obj (M.X p) ⟶ ER.obj (M.X p) ↦
          (Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X p) (K.X i)).hom ≫
            T.map (X := (ER.obj (M.X p), EL.obj (K.X i)))
              (Y := (ER.obj (M.X p), EL.obj (K.X j))) (f, EL.map (K.d i j)))
          (ER.map_id (M.X p)).symm).trans hn.symm))
    (by
      intro i j hij
      ext q : 1
      change (Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X i) (K.X q)).hom ≫
          T.map (X := (ER.obj (M.X i), EL.obj (K.X q)))
            (Y := (ER.obj (M.X j), EL.obj (K.X q)))
              (ER.map (M.d i j), 𝟙 (EL.obj (K.X q))) =
        S.map (X := (M.X i, K.X q)) (Y := (M.X j, K.X q)) (M.d i j, 𝟙 (K.X q)) ≫
          (Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X j) (K.X q)).hom
      have hn := Tensor.Relative.CoefficientChange.sheafIso_naturality.{u, v, w, z}
        R (M.X i) (K.X q) (M' := M.X j) (N' := K.X q) (M.d i j) (𝟙 (K.X q))
      exact (congrArg (fun f : EL.obj (K.X q) ⟶ EL.obj (K.X q) ↦
        (Tensor.Relative.CoefficientChange.sheafIso.{u, v, w, z} R (M.X i) (K.X q)).hom ≫
          T.map (X := (ER.obj (M.X i), EL.obj (K.X q)))
            (Y := (ER.obj (M.X j), EL.obj (K.X q))) (ER.map (M.d i j), f))
        (EL.map_id (K.X q)).symm).trans hn.symm)
  exact HomologicalComplex₂.total.mapIso e (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- The same cell filtration proves relative K-flatness after coefficient lowering.
The proof compares full coproduct totals, so it applies to unbounded complexes. -/
theorem generalCoefficientLiftModel_isKFlatFor
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    (generalCoefficientLiftModel.{u, v, w, z} G).IsKFlatFor (Tensor.Relative.curried.{u, v, w, max w z} R) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  let ER := (Tensor.Relative.CoefficientChange.rightEquivalence.{u, v, w, z} R).functor
  intro M _ hM
  have hM' : ((ER.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).Acyclic :=
    fun n ↦ (hM n).map ER
  let e := generalCoefficientLiftTensorIso.{u, v, w, z} M (generalCoefficientLiftModel.{u, v, w, z} G) ≪≫
    ((Tensor.Relative.curried.{u, v, max w z, max w z} (CoefficientLift.ring.{u, v, w, z} R)).map₂CochainComplex.obj
      ((ER.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).mapIso
        (generalCoefficientLiftModelCoefficientIso.{u, v, w, z} G)
  have hT := SheafOfModules.CellReplacement.model_isKFlatFor (E.functor.obj G) hM'
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso e).isZero_iff.mpr
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hT n))

set_option backward.isDefEq.respectTransparency false in
/-- Flatness of the lifted cell terms descends through the same natural tensor comparison. -/
theorem generalCoefficientLiftModel_isRelativelyFlat
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) (n : ℤ) :
    Tensor.Relative.IsRelativelyFlat R ((generalCoefficientLiftModel.{u, v, w, z} G).X n) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  change Tensor.Relative.IsRelativelyFlat.{w, u, v, max w z} R
    ((CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj
      ((SheafOfModules.CellReplacement.model (E.functor.obj G)).X n))
  apply Tensor.Relative.CoefficientChange.isRelativelyFlat_inverse.{w, u, v, z} R
    ((SheafOfModules.CellReplacement.model (E.functor.obj G)).X n)
  intro M M' f hf
  exact SheafOfModules.CellReplacement.model_isRelativelyFlat (E.functor.obj G) n f

end SheafOfModules.RingedSite.KFlat

namespace SheafOfModules.RingedSite.KFlat

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}]

/-! The relative K-flat certificate is the totalized form of the same displayed
cell filtration.  It is stated separately from ordinary `IsKFlat`, since no
commutativity of `R` is needed and the two notions have different tensor
functors. -/
theorem actualCellReplacement_isKFlatFor
    (G : CochainComplex (SheafOfModules.{w} R) ℤ)
    [(SheafOfModules.CellReplacement.relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : SheafOfModules.RingedSite.Noncommutative.RightModule R,
      ((SheafOfModules.CellReplacement.relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms] :
    (actualCellReplacement G).IsKFlatFor
      (SheafOfModules.CellReplacement.relativeTensorCurried (R := R)) := by
  exact SheafOfModules.CellReplacement.model_isKFlatFor G

/-- The canonical general-ring augmentation is degreewise epi.  This is the
presheaf cell-surjectivity certificate transported through the sheafification
counit; it does not use commutativity of the coefficient sheaf. -/
theorem actualCellAugmentation_epi
    (G : CochainComplex (SheafOfModules.{w} R) ℤ) (n : ℤ) :
    Epi ((actualCellAugmentation G).f n) := by
  have hpre : Epi ((SheafOfModules.CellReplacement.presheafAugmentation G).f n) := by
    let H := SheafOfModules.CellReplacement.underlying G
    apply PresheafOfModules.epi_of_surjective
    intro U x
    let c : PresheafOfModules.CellReplacement.Cell
        (PresheafOfModules.CellReplacement.seed H).augmentation (n + 1) U :=
      { x := (H.d n (n + 1)).app U x
        y := 0
        dx := by
          change ((H.d n (n + 1) ≫ H.d (n + 1) ((n + 1) + 1)).app U) x = 0
          rw [H.d_comp_d]
          rfl
        dy := by simp }
    let y := (biprod.inr : _ ⟶
      PresheafOfModules.CellReplacement.nextTerm
        (PresheafOfModules.CellReplacement.seed H).augmentation (n + 1)).app U
          (ModuleCat.freeMk c)
    let c' : PresheafOfModules.CellReplacement.Cell
        (PresheafOfModules.CellReplacement.stage H 1).augmentation n U :=
      { x := x
        y := y
        dx := by
          exact (PresheafOfModules.CellReplacement.augmentation_generator
            (PresheafOfModules.CellReplacement.seed H).augmentation (n + 1) U c).symm
        dy := by
          dsimp [y, PresheafOfModules.CellReplacement.stage,
            PresheafOfModules.CellReplacement.Stage.next,
            PresheafOfModules.CellReplacement.nextComplex]
          rw [CochainComplex.of_d]
          change ((biprod.inr ≫
            PresheafOfModules.CellReplacement.nextDifferential
              (PresheafOfModules.CellReplacement.seed H).augmentation (n + 1)).app U)
                (ModuleCat.freeMk c) = 0
          unfold PresheafOfModules.CellReplacement.nextDifferential
          rw [biprod.inr_desc]
          change ((biprod.inl :
            (PresheafOfModules.CellReplacement.seed H).complex.X ((n + 1) + 1) ⟶
            PresheafOfModules.CellReplacement.nextTerm
              (PresheafOfModules.CellReplacement.seed H).augmentation ((n + 1) + 1)).app U)
            ((PresheafOfModules.CellReplacement.evaluateY
              (PresheafOfModules.CellReplacement.seed H).augmentation (n + 1)).app U
                (ModuleCat.freeMk c)) = 0
          dsimp only [PresheafOfModules.CellReplacement.evaluateY,
            PresheafOfModules.freeObjDesc]
          erw [ModuleCat.freeDesc_apply]
          exact map_zero _ }
    let z := (biprod.inr : _ ⟶
      PresheafOfModules.CellReplacement.nextTerm
        (PresheafOfModules.CellReplacement.stage H 1).augmentation n).app U
          (ModuleCat.freeMk c')
    refine ⟨((colimit.ι (PresheafOfModules.CellReplacement.diagram H) 2).f n).app U z, ?_⟩
    have h := PresheafOfModules.CellReplacement.stage_augmentation H 2
    have hn := congrArg (fun f ↦ (f.f n).app U) h
    have hx := ConcreteCategory.congr_hom hn z
    exact hx.trans (PresheafOfModules.CellReplacement.augmentation_generator
      (PresheafOfModules.CellReplacement.stage H 1).augmentation n U c')
  change Epi (((PresheafOfModules.sheafificationAdjunction.{w}
    (𝟙 R.obj)).homEquiv _ _).symm _)
  rw [Adjunction.homEquiv_counit]
  have hmap : Epi ((PresheafOfModules.sheafification (𝟙 R.obj)).map
      ((SheafOfModules.CellReplacement.presheafAugmentation G).f n)) :=
    Functor.map_epi _ _
  haveI : IsIso (PresheafOfModules.sheafificationAdjunction.{w}
      (𝟙 R.obj)).counit := inferInstance
  haveI : IsIso ((PresheafOfModules.sheafificationAdjunction.{w}
      (𝟙 R.obj)).counit.app (G.X n)) := inferInstance
  apply (epi_comp_iff_of_isIso _ ((PresheafOfModules.sheafificationAdjunction.{w}
      (𝟙 R.obj)).counit.app (G.X n))).mpr
  exact hmap

end SheafOfModules.RingedSite.KFlat

namespace SheafOfModules.RingedSite.KFlat

attribute [local instance] coefficientChangeHasSheafify coefficientChangeModuleHomology
  coefficientChangeSheafCoproducts

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The fixed lowered cell augmentation is an epimorphism in every degree. -/
theorem generalCoefficientLiftAugmentation_epi
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) (n : ℤ) :
    Epi ((generalCoefficientLiftAugmentation.{u, v, w, z} G).f n) := by
  let E := CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  let F := (CoefficientLift.equivalence.{u, v, w, z} R).inverse
  letI : Epi ((SheafOfModules.CellReplacement.augmentation (E.functor.obj G)).f n) :=
    actualCellAugmentation_epi (E.functor.obj G) n
  letI : IsIso (E.unitIso.inv.app G) := (E.unitIso.symm.app G).isIso_hom
  have hmap : Epi (F.map ((SheafOfModules.CellReplacement.augmentation (E.functor.obj G)).f n)) :=
    Functor.map_epi F _
  change Epi (F.map ((SheafOfModules.CellReplacement.augmentation (E.functor.obj G)).f n) ≫
    (E.unitIso.inv.app G).f n)
  have hi : IsIso ((E.unitIso.inv.app G).f n) :=
    inferInstanceAs (IsIso ((HomologicalComplex.eval _ _ n).map (E.unitIso.inv.app G)))
  exact (@epi_comp_iff_of_isIso _ _ _ _ _ _ _ hi).mpr hmap

/-- A localization comparison whose forward arrow is the image of the fixed augmentation.
It applies to every functor inverting quasi-isomorphisms, including the derived localization. -/
def generalCoefficientLiftLocalizationIso
    {D : Type*} [Category* D]
    (L : CochainComplex (SheafOfModules.{max w z} R) ℤ ⥤ D)
    (hL : (HomologicalComplex.quasiIso (SheafOfModules.{max w z} R)
      (ComplexShape.up ℤ)).IsInvertedBy L) :
    generalCoefficientLiftFunctor.{u, v, w, z} (R := R) ⋙ L ≅ L :=
  NatIso.ofComponents
    (fun G ↦ @asIso D _ _ _ (L.map (generalCoefficientLiftAugmentation.{u, v, w, z} G))
      (hL (generalCoefficientLiftAugmentation.{u, v, w, z} G)
        (generalCoefficientLiftAugmentation_quasiIso_of_hasSheafify.{u, v, w, z} G)))
    (by
      intro G H a
      change L.map (generalCoefficientLiftModelMap.{u, v, w, z} a) ≫
          L.map (generalCoefficientLiftAugmentation.{u, v, w, z} H) =
        L.map (generalCoefficientLiftAugmentation.{u, v, w, z} G) ≫ L.map a
      rw [← L.map_comp, ← L.map_comp, generalCoefficientLiftAugmentation_naturality])

@[simp]
theorem generalCoefficientLiftLocalizationIso_hom_app
    {D : Type*} [Category* D]
    (L : CochainComplex (SheafOfModules.{max w z} R) ℤ ⥤ D)
    (hL : (HomologicalComplex.quasiIso (SheafOfModules.{max w z} R)
      (ComplexShape.up ℤ)).IsInvertedBy L)
    (G : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    (generalCoefficientLiftLocalizationIso L hL).hom.app G =
      L.map (generalCoefficientLiftAugmentation.{u, v, w, z} G) := rfl

end SheafOfModules.RingedSite.KFlat
