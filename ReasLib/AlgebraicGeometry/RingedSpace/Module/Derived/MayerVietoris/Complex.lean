module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The module-sheaf Mayer--Vietoris row

The two inclusions are transposes of the restriction of the extension--restriction unit.
The last map is the difference of the two counits. These are the underived maps used on
every degree of the cochain Mayer--Vietoris row.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated TopologicalSpace
noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.MayerVietoris.Underived

variable {X : RingedSpace.{u}}

/-- The existing module restriction and extension by zero, composed. -/
abbrev lowerShriek (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] : X.Modules ⥤ X.Modules :=
  moduleRestrictionToOpen X U ⋙ moduleExtensionByZeroFromOpen X U

/-- The unit restricted to a smaller open, using the existing composition comparison. -/
def overlapUnit {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (M : X.Modules) :
    (moduleRestrictionToOpen X W).obj M ⟶
      (moduleRestrictionToOpen X W).obj ((lowerShriek U).obj M) :=
  ((OpenSubspace.Restriction.compIso X h).app M).inv ≫
    (moduleRestrictionBetweenOpens X h).map
      ((OpenSubspace.ExtensionByZero.adjunction X U).unit.app
        ((moduleRestrictionToOpen X U).obj M)) ≫
    ((OpenSubspace.Restriction.compIso X h).app ((lowerShriek U).obj M)).hom

/-- The canonical map of supported submodules for an inclusion of opens. -/
def inclusion {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (M : X.Modules) :
    (lowerShriek W).obj M ⟶ (lowerShriek U).obj M :=
  ((OpenSubspace.ExtensionByZero.adjunction X W).homEquiv _ _).symm (overlapUnit h M)

set_option backward.isDefEq.respectTransparency false in
/-- Transposition of composition with a supported inclusion is ordinary restriction. -/
theorem inclusion_comp {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (M N : X.Modules) (g : (lowerShriek U).obj M ⟶ N) :
    (OpenSubspace.ExtensionByZero.adjunction X W).homEquiv _ _ (inclusion h M ≫ g) =
      ((OpenSubspace.Restriction.compIso X h).app M).inv ≫
        (moduleRestrictionBetweenOpens X h).map
          ((OpenSubspace.ExtensionByZero.adjunction X U).homEquiv _ _ g) ≫
        ((OpenSubspace.Restriction.compIso X h).app N).hom := by
  rw [Adjunction.homEquiv_naturality_right]
  simp only [inclusion, Equiv.apply_symm_apply, overlapUnit, Category.assoc,
    Adjunction.homEquiv_unit, Functor.map_comp, Iso.app_hom]
  rw [← (OpenSubspace.Restriction.compIso X h).hom.naturality g]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The supported inclusion commutes with the counit to the original module. -/
theorem inclusion_counit {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (M : X.Modules) :
    inclusion h M ≫ (OpenSubspace.ExtensionByZero.adjunction X U).counit.app M =
      (OpenSubspace.ExtensionByZero.adjunction X W).counit.app M := by
  apply ((OpenSubspace.ExtensionByZero.adjunction X W).homEquiv _ _).injective
  rw [inclusion_comp]
  simp only [CategoryTheory.Functor.id_obj]
  simp only [Adjunction.homEquiv_unit, Adjunction.right_triangle_components,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Iso.inv_hom_id]

/-- The counit is injective on every stalk: it is an isomorphism on the open and has zero
source off the open. -/
theorem counit_stalk_mono (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (M : X.Modules) (x : X) :
    Mono ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map
      ((OpenSubspace.ExtensionByZero.adjunction X W).counit.app M)) := by
  by_cases hx : x ∈ W
  · letI := AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.counit_stalk_isIso_of_mem X W M hx
    infer_instance
  · exact (AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.stalk_isZero_of_not_mem X W
      ((moduleRestrictionToOpen X W).obj M) hx).mono _

/-- The supported counit is a monomorphism of module sheaves. -/
theorem counit_mono (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (M : X.Modules) : Mono ((OpenSubspace.ExtensionByZero.adjunction X W).counit.app M) :=
  (SheafOfModules.mono_iff_stalkFunctor_map_mono X.ringCatSheaf _).mpr
    (counit_stalk_mono W M)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical supported inclusions are natural in the ambient module. -/
theorem inclusion_naturality {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) {M N : X.Modules} (f : M ⟶ N) :
    (lowerShriek W).map f ≫ inclusion h N = inclusion h M ≫ (lowerShriek U).map f := by
  letI := counit_mono U N
  apply (cancel_mono ((OpenSubspace.ExtensionByZero.adjunction X U).counit.app N)).mp
  rw [Category.assoc, inclusion_counit, Category.assoc,
    (OpenSubspace.ExtensionByZero.adjunction X U).counit.naturality,
    ← Category.assoc, inclusion_counit]
  exact (OpenSubspace.ExtensionByZero.adjunction X W).counit.naturality f

private instance lowerShriek_additive (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    (lowerShriek (X := X) W).Additive := by
  letI := OpenSubspace.Restriction.additive X W
  infer_instance

/-- The supported inclusion on cochain complexes is given degree by degree. -/
def cochainInclusion {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (K : CochainComplex X.Modules ℤ) :
    ((lowerShriek W).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((lowerShriek U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f n := inclusion h (K.X n)
  comm' := by
    intro i j hij
    exact (inclusion_naturality h (K.d i j)).symm

/-- The counit on cochain complexes is the actual module counit in each degree. -/
def cochainCounit (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (K : CochainComplex X.Modules ℤ) :
    ((lowerShriek W).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K where
  f n := (OpenSubspace.ExtensionByZero.adjunction X W).counit.app (K.X n)
  comm' := by
    intro i j hij
    exact ((OpenSubspace.ExtensionByZero.adjunction X W).counit.naturality (K.d i j)).symm

/-- The cochain inclusion still commutes with the two actual counits. -/
theorem cochainInclusion_counit {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (K : CochainComplex X.Modules ℤ) :
    cochainInclusion h K ≫ cochainCounit U K = cochainCounit W K := by
  apply HomologicalComplex.hom_ext
  intro n
  exact inclusion_counit h (K.X n)

/-- The composite of derived restriction and extension is computed by the actual termwise
supported complex, through the existing exact-functor comparisons. -/
def derivedLowerShriekFactors (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (K : CochainComplex X.Modules ℤ) :
    (moduleRestrictionToOpenDerived X W ⋙ moduleExtensionByZeroFromOpenDerived X W).obj
        (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((lowerShriek W).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  letI := OpenSubspace.Restriction.additive X W
  exact (moduleExtensionByZeroFromOpenDerived X W).mapIso
      (moduleRestrictionToOpenDerivedFactors X W K) ≪≫
    (moduleExtensionByZeroFromOpen X W).mapDerivedCategoryFactors.app
      ((moduleRestrictionComplexToOpen X W).obj K) ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (moduleRestrictionToOpen X W ⋙ moduleExtensionByZeroFromOpen X W))
        (ComplexShape.up ℤ)).app K)

set_option backward.isDefEq.respectTransparency false in
/-- The factorization identifies the ordinary degreewise counit with the specified derived
extension--restriction counit. -/
@[reassoc] theorem derivedLowerShriekFactors_counit (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (K : CochainComplex X.Modules ℤ) :
    (derivedLowerShriekFactors W K).hom ≫ DerivedCategory.Q.map (cochainCounit W K) =
      (OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app
        (DerivedCategory.Q.obj K) := by
  letI := OpenSubspace.Restriction.additive X W
  have hc :
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (moduleRestrictionToOpen X W ⋙ moduleExtensionByZeroFromOpen X W))
        (ComplexShape.up ℤ)).hom.app K) ≫ cochainCounit W K =
      (Adjunction.mapHomologicalComplexAdjunction
        (OpenSubspace.ExtensionByZero.adjunction X W) (ComplexShape.up ℤ)).counit.app K := by
    apply HomologicalComplex.hom_ext
    intro n
    change 𝟙 _ ≫ (OpenSubspace.ExtensionByZero.adjunction X W).counit.app (K.X n) = _
    exact Category.id_comp _
  dsimp only [OpenSubspace.ExtensionByZero.derivedAdjunction, Adjunction.mapDerivedCategory]
  rw [Adjunction.localization_counit_app]
  dsimp only [Functor.MapDerivedCategory.catCommSq, CatCommSq.iso]
  simp only [derivedLowerShriekFactors, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_inv, Category.assoc]
  rw [← DerivedCategory.Q.map_comp, hc]
  rfl

variable (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]

/-- The two supported inclusions form the intersection square over the original module. -/
theorem intersectionSquare (M : X.Modules) :
    CommSq (inclusion (X := X) (W := U ⊓ V) inf_le_left M)
      (inclusion (X := X) (W := U ⊓ V) inf_le_right M)
      ((OpenSubspace.ExtensionByZero.adjunction X U).counit.app M)
      ((OpenSubspace.ExtensionByZero.adjunction X V).counit.app M) :=
  ⟨(inclusion_counit inf_le_left M).trans (inclusion_counit inf_le_right M).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- On stalks the intersection square is cartesian, including points off both opens. -/
theorem intersectionSquare_stalk_isPullback (M : X.Modules) (x : X) :
    let F := SheafOfModules.stalkFunctor X.ringCatSheaf x
    IsPullback (F.map (inclusion (X := X) (W := U ⊓ V) inf_le_left M))
      (F.map (inclusion (X := X) (W := U ⊓ V) inf_le_right M))
      (F.map ((OpenSubspace.ExtensionByZero.adjunction X U).counit.app M))
      (F.map ((OpenSubspace.ExtensionByZero.adjunction X V).counit.app M)) := by
  let F := SheafOfModules.stalkFunctor X.ringCatSheaf x
  let sq := (intersectionSquare U V M).map F
  by_cases hxU : x ∈ U
  · letI := AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.counit_stalk_isIso_of_mem X U M hxU
    haveI : IsIso (F.map (inclusion (X := X) (W := U ⊓ V) inf_le_right M)) := by
      by_cases hxV : x ∈ V
      · letI := AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.counit_stalk_isIso_of_mem X V M hxV
        letI := AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.counit_stalk_isIso_of_mem X (U ⊓ V) M
          (show x ∈ U ⊓ V from ⟨hxU, hxV⟩)
        have h : F.map (inclusion (X := X) (W := U ⊓ V) inf_le_right M) =
            F.map ((OpenSubspace.ExtensionByZero.adjunction X (U ⊓ V)).counit.app M) ≫
              inv (F.map ((OpenSubspace.ExtensionByZero.adjunction X V).counit.app M)) := by
          apply (cancel_mono
            (F.map ((OpenSubspace.ExtensionByZero.adjunction X V).counit.app M))).mp
          rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
            ← F.map_comp, inclusion_counit]
        rw [h]
        infer_instance
      · exact (AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.stalk_isZero_of_not_mem X (U ⊓ V)
            ((moduleRestrictionToOpen X (U ⊓ V)).obj M) (fun h ↦ hxV h.2)).isIso
          (AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.stalk_isZero_of_not_mem X V
            ((moduleRestrictionToOpen X V).obj M) hxV) _
    exact IsPullback.of_vert_isIso sq
  · haveI : IsIso (F.map (inclusion (X := X) (W := U ⊓ V) inf_le_left M)) :=
      (AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.stalk_isZero_of_not_mem X (U ⊓ V)
          ((moduleRestrictionToOpen X (U ⊓ V)).obj M) (fun h ↦ hxU h.1)).isIso
        (AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.stalk_isZero_of_not_mem X U
          ((moduleRestrictionToOpen X U).obj M) hxU) _
    letI := counit_stalk_mono V M x
    exact IsPullback.of_horiz_isIso_mono sq

set_option backward.isDefEq.respectTransparency false in
/-- The supported module on the intersection is the pullback of the two supported modules. -/
theorem intersectionSquare_isPullback (M : X.Modules) :
    IsPullback (inclusion (X := X) (W := U ⊓ V) inf_le_left M)
      (inclusion (X := X) (W := U ⊓ V) inf_le_right M)
      ((OpenSubspace.ExtensionByZero.adjunction X U).counit.app M)
      ((OpenSubspace.ExtensionByZero.adjunction X V).counit.app M) := by
  let F (x : X) := SheafOfModules.stalkFunctor X.ringCatSheaf x
  have hF : JointlyReflectIsomorphisms F :=
    { isIso := by
        intro A B f hf
        exact (SheafOfModules.isIso_iff_stalkFunctor_map_iso X.ringCatSheaf f).mpr
          (fun x ↦ hf x) }
  refine ⟨intersectionSquare U V M, ⟨?_⟩⟩
  apply hF.jointlyReflectsLimit
  intro x
  exact (isLimitMapConePullbackConeEquiv (F x) (intersectionSquare U V M).w).symm
    (intersectionSquare_stalk_isPullback U V M x).isLimit

/-- The canonical module-sheaf Mayer--Vietoris short complex, with signs fixed by the
intersection square. -/
abbrev shortComplex (M : X.Modules) : ShortComplex X.Modules :=
  (intersectionSquare U V M).shortComplex'

set_option backward.isDefEq.respectTransparency false in
/-- The module-sheaf Mayer--Vietoris row is short exact when the two opens cover. -/
theorem shortComplex_shortExact (hUV : U ⊔ V = ⊤) (M : X.Modules) :
    (shortComplex U V M).ShortExact := by
  have hp := intersectionSquare_isPullback U V M
  haveI : Mono (shortComplex U V M).f := hp.mono_shortComplex'_f
  haveI : Epi (shortComplex U V M).g := by
    rw [SheafOfModules.epi_iff_stalkFunctor_map_epi X.ringCatSheaf]
    intro x
    let F := SheafOfModules.stalkFunctor X.ringCatSheaf x
    by_cases hxU : x ∈ U
    · letI := AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.counit_stalk_isIso_of_mem X U M hxU
      haveI : Epi (F.map biprod.inl ≫ F.map (shortComplex U V M).g) := by
        rw [← F.map_comp]
        change Epi (F.map (biprod.inl ≫ biprod.desc _ _))
        rw [biprod.inl_desc]
        infer_instance
      exact epi_of_epi (F.map biprod.inl) _
    · have hxV : x ∈ V := by
        have h : x ∈ U ⊔ V := by rw [hUV]; trivial
        exact h.resolve_left hxU
      letI := AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero.counit_stalk_isIso_of_mem X V M hxV
      haveI : Epi (F.map biprod.inr ≫ F.map (shortComplex U V M).g) := by
        rw [← F.map_comp]
        change Epi (F.map (biprod.inr ≫ biprod.desc _ _))
        rw [biprod.inr_desc, F.map_neg]
        infer_instance
      exact epi_of_epi (F.map biprod.inr) _
  exact { exact := hp.exact_shortComplex' }

/-- The degreewise supported intersection square of a cochain complex. -/
theorem cochainIntersectionSquare (K : CochainComplex X.Modules ℤ) :
    CommSq (cochainInclusion (X := X) (W := U ⊓ V) inf_le_left K)
      (cochainInclusion (X := X) (W := U ⊓ V) inf_le_right K)
      (cochainCounit U K) (cochainCounit V K) :=
  ⟨(cochainInclusion_counit inf_le_left K).trans
    (cochainInclusion_counit inf_le_right K).symm⟩

/-- The canonical Mayer--Vietoris row of cochain complexes. -/
abbrev cochainShortComplex (K : CochainComplex X.Modules ℤ) :
    ShortComplex (CochainComplex X.Modules ℤ) :=
  (cochainIntersectionSquare U V K).shortComplex'

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the cochain row is the canonical module-sheaf row in that degree. -/
def cochainShortComplexEvalIso (K : CochainComplex X.Modules ℤ) (n : ℤ) :
    (cochainShortComplex U V K).map
        (HomologicalComplex.eval X.Modules (ComplexShape.up ℤ) n) ≅
      shortComplex U V (K.X n) := by
  let ev := HomologicalComplex.eval X.Modules (ComplexShape.up ℤ) n
  let A := ((lowerShriek U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let B := ((lowerShriek V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  refine ShortComplex.isoMk (Iso.refl _) (ev.mapBiprod A B) (Iso.refl _) ?_ ?_
  · change biprod.lift (inclusion (X := X) (W := U ⊓ V) inf_le_left (K.X n))
        (inclusion (X := X) (W := U ⊓ V) inf_le_right (K.X n)) =
      ev.map (biprod.lift (cochainInclusion (X := X) (W := U ⊓ V) inf_le_left K)
        (cochainInclusion (X := X) (W := U ⊓ V) inf_le_right K)) ≫ (ev.mapBiprod A B).hom
    exact (biprod.map_lift_mapBiprod ev A B
        (cochainInclusion (X := X) (W := U ⊓ V) inf_le_left K)
        (cochainInclusion (X := X) (W := U ⊓ V) inf_le_right K)).symm
  · change (ev.mapBiprod A B).hom ≫
        biprod.desc (ev.map (cochainCounit U K)) (ev.map (-cochainCounit V K)) =
      ev.map (biprod.desc (cochainCounit U K) (-cochainCounit V K))
    exact biprod.mapBiprod_hom_desc ev A B (cochainCounit U K) (-cochainCounit V K)

/-- The actual cochain Mayer--Vietoris row is short exact degree by degree. -/
theorem cochainShortComplex_shortExact (hUV : U ⊔ V = ⊤)
    (K : CochainComplex X.Modules ℤ) : (cochainShortComplex U V K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ShortComplex.shortExact_of_iso (cochainShortComplexEvalIso U V K n).symm
    (shortComplex_shortExact U V hUV (K.X n))

/-- The actual cochain row gives a distinguished triangle after localization. -/
theorem exists_cochain_distinguishedTriangle (hUV : U ⊔ V = ⊤)
    (K : CochainComplex X.Modules ℤ) :
    ∃ δ : DerivedCategory.Q.obj K ⟶
        (DerivedCategory.Q.obj (cochainShortComplex U V K).X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (DerivedCategory.Q.map (cochainShortComplex U V K).f)
        (DerivedCategory.Q.map (cochainShortComplex U V K).g) δ ∈
          distTriang (ModuleDerived X) := by
  let hS := cochainShortComplex_shortExact U V hUV K
  exact ⟨DerivedCategory.triangleOfSESδ hS, DerivedCategory.triangleOfSES_distinguished hS⟩

end AlgebraicGeometry.RingedSpace.ModuleDerived.MayerVietoris.Underived
