module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ThickeningSections.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TopologicalInvariance.Proof
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Characterization
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic

/-!
# The fixed section carrier as an étale extension

The total presheaf consists of a `Y`-point and a small relative section on its
closed fibre. Mathlib's `YonedaCollection` is an explicit dependent sum in
`Type u`; no representing space is selected. The descended atlas and its
relation quotient are used only inside the algebraicity proof.

This construction is separate from the legacy `etaleExtend` API.
-/

@[expose] public section

open CategoryTheory Limits Opposite OverPresheafAux

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ThickeningConstruction

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The fixed small carrier, including the structure point in `Y`. -/
def presheaf (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X) :
    (Over S)ᵒᵖ ⥤ Type u :=
  yonedaCollectionPresheaf Y.functorOfPoints (ThickeningSections.Small.presheaf i U)

/-- Projection from the dependent sum to its `Y`-point. -/
def projection (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X) :
    presheaf i U ⟶ Y.functorOfPoints :=
  yonedaCollectionPresheafToA (ThickeningSections.Small.presheaf i U)

/-- Recover exactly the original small relative section presheaf over `Y`.
Both directions are mathlib's explicit dependent-sum and subtype maps. -/
def relativeSectionsIso (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X) :
    restrictedYonedaObj (projection i U) ≅ ThickeningSections.Small.presheaf i U :=
  (overEquivPresheafCostructuredArrow Y.functorOfPoints).counitIso.app
    (ThickeningSections.Small.presheaf i U)

/-- A cartesian lift gives a specified forward comparison on scheme points.
The map on closed fibres is the actual pullback map, followed by `c`. -/
def comparisonApp (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    {V : AlgebraicSpace S} (q : V ⟶ Y) (c : pullback q i ⟶ U.left)
    (hc : c ≫ U.hom = pullback.snd q i) (T : Over S)
    (z : V.functorOfPoints.obj (op T)) : (presheaf i U).obj (op T) := by
  let a : ofOver T ⟶ V := yonedaEquiv.symm z
  let t : ThickeningSections.Small.Test Y := CostructuredArrow.mk (a ≫ q)
  let b : ThickeningSections.Small.fiber i t ⟶ pullback q i :=
    pullback.lift (pullback.fst (a ≫ q) i ≫ a) (pullback.snd (a ≫ q) i)
      (by simp only [Category.assoc, pullback.condition])
  let s : ((Over.pullback i).obj ((ThickeningSections.Small.testToOver Y).obj t)) ⟶
      Over.mk U.hom := Over.homMk (b ≫ c) (by
        change (b ≫ c) ≫ U.hom = pullback.snd (a ≫ q) i
        rw [Category.assoc, hc]
        exact pullback.lift_snd _ _ _)
  exact YonedaCollection.mk (a ≫ q)
    ((ThickeningSections.Small.sectionsEquiv i U t).symm s)

/-- Naturality of the specified forward comparison. -/
theorem comparisonApp_naturality (i : X ⟶ Y) [IsClosedImmersion i]
    (U : spacesEtaleSite X) {V : AlgebraicSpace S} (q : V ⟶ Y)
    (c : pullback q i ⟶ U.left) (hc : c ≫ U.hom = pullback.snd q i)
    {T T' : Over S} (f : T' ⟶ T) (z : V.functorOfPoints.obj (op T)) :
    (presheaf i U).map f.op (comparisonApp i U q c hc T z) =
      comparisonApp i U q c hc T' (V.functorOfPoints.map f.op z) := by
  sorry

/-- The comparison is defined by its forward formula, without choosing an inverse. -/
def comparison (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    {V : AlgebraicSpace S} (q : V ⟶ Y) (c : pullback q i ⟶ U.left)
    (hc : c ≫ U.hom = pullback.snd q i) : V.functorOfPoints ⟶ presheaf i U where
  app T := TypeCat.ofHom (comparisonApp i U q c hc T.unop)
  naturality {T T'} f := by
    ext z
    exact (comparisonApp_naturality i U q c hc f.unop z).symm

/-- The comparison retains the given structural morphism. -/
@[reassoc]
theorem comparison_projection (i : X ⟶ Y) [IsClosedImmersion i]
    (U : spacesEtaleSite X) {V : AlgebraicSpace S} (q : V ⟶ Y)
    (c : pullback q i ⟶ U.left) (hc : c ≫ U.hom = pullback.snd q i) :
    comparison i U q c hc ≫ projection i U = q := by
  ext T z
  change YonedaCollection.yonedaEquivFst
    (YonedaCollection.mk ((yonedaEquiv.symm z : ofOver T.unop ⟶ V) ≫ q) _) = _
  simp only [YonedaCollection.yonedaEquivFst_eq, YonedaCollection.mk_fst,
    yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Formal étaleness identifies a cartesian étale lift with these very sections.
Only the invertibility of this specified forward map is asserted. -/
theorem comparison_isIso (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X)
    {V : AlgebraicSpace S} (q : V ⟶ Y) [Etale q]
    (c : pullback q i ⟶ U.left) [IsIso c]
    (hc : c ≫ U.hom = pullback.snd q i) : IsIso (comparison i U q c hc) := by
  sorry

/-- Algebraicity is transferred from the actual descended relation quotient.
All witnesses (including the quotient and its closed-fibre identification)
are eliminated in Prop. The resulting space keeps `presheaf i U` as carrier. -/
theorem presheaf_isAlgebraicSpace (i : X ⟶ Y) [IsThickening i]
    (U : spacesEtaleSite X) : IsAlgebraicSpace (presheaf i U) := by
  obtain ⟨T, p, V, B, a, t, s, hp, hsp, hQ⟩ :=
    EtalePullbackDescent.exists_etaleQuotient_descent_of_atlas i U
  obtain ⟨hP, hQ⟩ := hQ
  letI := hP
  obtain ⟨q, hq, hfac, e, he₀, he₁⟩ := hQ
  letI := hq
  letI := comparison_isIso i U q e.hom he₁
  exact IsAlgebraicSpace.of_iso (asIso (comparison i U q e.hom he₁)).symm

/-- Package precisely the fixed small section carrier; no object is selected. -/
def space (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) : AlgebraicSpace S :=
  Obj.mk (presheaf i U) (presheaf_isAlgebraicSpace i U)

@[simp]
theorem space_functorOfPoints (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    (space i U).functorOfPoints = presheaf i U := rfl

/-- The structure morphism is the dependent-sum projection. -/
def hom (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) : space i U ⟶ Y :=
  projection i U

/-- The fixed-carrier structure morphism is étale. -/
theorem hom_etale (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    Etale (hom i U) := by
  obtain ⟨T, p, V, B, a, t, s, hp, hsp, hQ⟩ :=
    EtalePullbackDescent.exists_etaleQuotient_descent_of_atlas i U
  obtain ⟨hP, hQ⟩ := hQ
  letI := hP
  obtain ⟨q, hq, hfac, e, he₀, he₁⟩ := hQ
  letI := hq
  letI := comparison_isIso i U q e.hom he₁
  let d := asIso (comparison i U q e.hom he₁)
  let d' : (EtalePullbackDescent.descendedSchemeRelation t s).etaleQuotientSpace ≅
      space i U :=
    { hom := d.hom
      inv := d.inv
      hom_inv_id := d.hom_inv_id
      inv_hom_id := d.inv_hom_id }
  have h : hom i U = d'.inv ≫ q := by
    rw [← comparison_projection i U q e.hom he₁]
    change hom i U = d.inv ≫ d.hom ≫ hom i U
    simp
  rw [h]
  infer_instance

/-- The closed-fibre projection lies over `X`, since `i` is a monomorphism. -/
theorem closedProjection_over (i : X ⟶ Y) [IsClosedImmersion i]
    (U : spacesEtaleSite X) :
    pullback.fst (U.hom ≫ i) i ≫ U.hom = pullback.snd (U.hom ≫ i) i := by
  apply (cancel_mono i).mp
  simpa only [Category.assoc] using (pullback.condition (f := U.hom ≫ i) (g := i))

/-- The tautological closed-fibre section on each scheme-valued point of `U`.
It is the comparison formula for the projection to `U` itself. -/
def immersionApp (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X)
    (T : Over S) (z : U.left.functorOfPoints.obj (op T)) :
    (presheaf i U).obj (op T) :=
  comparisonApp i U (U.hom ≫ i) (pullback.fst (U.hom ≫ i) i)
    (closedProjection_over i U) T z

/-- Naturality of the tautological closed-fibre sections. -/
theorem immersionApp_naturality (i : X ⟶ Y) [IsThickening i]
    (U : spacesEtaleSite X) {T T' : Over S} (f : T' ⟶ T)
    (z : U.left.functorOfPoints.obj (op T)) :
    (presheaf i U).map f.op (immersionApp i U T z) =
      immersionApp i U T' (U.left.functorOfPoints.map f.op z) :=
  comparisonApp_naturality i U (U.hom ≫ i) (pullback.fst (U.hom ≫ i) i)
    (closedProjection_over i U) f z

/-- The specified closed-fibre arrow, using tautological sections. -/
def immersion (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    U.left ⟶ space i U :=
  comparison i U (U.hom ≫ i) (pullback.fst (U.hom ≫ i) i) (closedProjection_over i U)

@[reassoc]
theorem immersion_hom (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    immersion i U ≫ hom i U = U.hom ≫ i :=
  comparison_projection i U (U.hom ≫ i) (pullback.fst (U.hom ≫ i) i)
    (closedProjection_over i U)

/-- The square for the specified tautological arrow is cartesian. -/
theorem isPullback (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    IsPullback (immersion i U) U.hom (hom i U) i := by
  sorry

/-- The designated map into the closed fibre. -/
def toClosedFiber (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    U.left ⟶ pullback (hom i U) i :=
  pullback.lift (immersion i U) U.hom (immersion_hom i U)

/-- Invertibility is recorded for the designated map, rather than an arbitrary iso. -/
theorem toClosedFiber_isIso (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    IsIso (toClosedFiber i U) := by
  have h : toClosedFiber i U = (isPullback i U).isoPullback.hom := by
    apply pullback.hom_ext
    · simp [toClosedFiber]
    · simp [toClosedFiber]
  rw [h]
  infer_instance

/-- The specified closed-fibre isomorphism; its forward map is `toClosedFiber`. -/
def closedFiberIso (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    U.left ≅ pullback (hom i U) i := by
  letI := toClosedFiber_isIso i U
  exact asIso (toClosedFiber i U)

@[simp, reassoc]
theorem closedFiberIso_hom_fst (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    (closedFiberIso i U).hom ≫ pullback.fst (hom i U) i = immersion i U :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
theorem closedFiberIso_hom_snd (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    (closedFiberIso i U).hom ≫ pullback.snd (hom i U) i = U.hom :=
  pullback.lift_snd _ _ _

/-- The inverse identifies the specified closed-subspace arrow with the projection. -/
@[simp, reassoc]
theorem closedFiberIso_inv_immersion (i : X ⟶ Y) [IsThickening i]
    (U : spacesEtaleSite X) :
    (closedFiberIso i U).inv ≫ immersion i U = pullback.fst (hom i U) i := by
  apply (cancel_epi (closedFiberIso i U).hom).mp
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, closedFiberIso_hom_fst]

@[simp, reassoc]
theorem closedFiberIso_inv_hom (i : X ⟶ Y) [IsThickening i]
    (U : spacesEtaleSite X) :
    (closedFiberIso i U).inv ≫ U.hom = pullback.snd (hom i U) i := by
  apply (cancel_epi (closedFiberIso i U).hom).mp
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, closedFiberIso_hom_snd]

/-- An arbitrary thickening gives an arbitrary thickening on the closed fibre. -/
theorem immersion_isThickening (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    IsThickening (immersion i U) := by
  have hclosed : IsClosedImmersion (immersion i U) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion S)
      (isPullback i U).flip (inferInstance : IsClosedImmersion i)
  have hsurj : Surjective (immersion i U) :=
    MorphismProperty.of_isPullback (P := @Surjective S)
      (isPullback i U).flip (inferInstance : Surjective i)
  letI := hclosed
  letI := hsurj
  infer_instance

/-- Postcomposition on the fixed small relative sections. -/
def sectionMap (i : X ⟶ Y) [IsClosedImmersion i] {U V : spacesEtaleSite X}
    (φ : U ⟶ V) : ThickeningSections.Small.presheaf i U ⟶
      ThickeningSections.Small.presheaf i V where
  app T := TypeCat.ofHom fun s =>
    (ThickeningSections.Small.sectionsEquiv i V T.unop).symm
      (ThickeningSections.Small.sectionsEquiv i U T.unop s ≫
        Over.homMk φ.left φ.w)
  naturality {T T'} f := by
    ext s
    change (ThickeningSections.Small.sectionsEquiv i V T'.unop).symm
        (ThickeningSections.Small.sectionsEquiv i U T'.unop
          (ThickeningSections.Small.restrict i U f.unop s) ≫ Over.homMk φ.left φ.w) =
      ThickeningSections.Small.restrict i V f.unop
        ((ThickeningSections.Small.sectionsEquiv i V T.unop).symm
          (ThickeningSections.Small.sectionsEquiv i U T.unop s ≫ Over.homMk φ.left φ.w))
    apply (ThickeningSections.Small.sectionsEquiv i V T'.unop).injective
    rw [Equiv.apply_symm_apply, ThickeningSections.Small.sectionsEquiv_restrict,
      ThickeningSections.Small.sectionsEquiv_restrict, Equiv.apply_symm_apply]
    rfl

/-- Every map of the original étale objects acts on the same fixed carriers. -/
def map (i : X ⟶ Y) [IsThickening i] {U V : spacesEtaleSite X} (φ : U ⟶ V) :
    space i U ⟶ space i V :=
  yonedaCollectionPresheafMap₁ (sectionMap i φ)

@[reassoc]
theorem map_hom (i : X ⟶ Y) [IsThickening i]
    {U V : spacesEtaleSite X} (φ : U ⟶ V) : map i φ ≫ hom i V = hom i U := by
  change yonedaCollectionPresheafMap₁ (sectionMap i φ) ≫ projection i V = projection i U
  ext T s
  exact YonedaCollection.map₁_yonedaEquivFst (sectionMap i φ) s

/-- The tautological closed-fibre arrow is natural in the étale object. -/
@[reassoc]
theorem immersion_naturality (i : X ⟶ Y) [IsThickening i]
    {U V : spacesEtaleSite X} (φ : U ⟶ V) :
    immersion i U ≫ map i φ = φ.left ≫ immersion i V := by
  sorry

/-- Naturality uses the actual map between the two categorical closed fibres. -/
@[reassoc]
theorem closedFiberIso_naturality (i : X ⟶ Y) [IsThickening i]
    {U V : spacesEtaleSite X} (φ : U ⟶ V) :
    (closedFiberIso i U).hom ≫
        pullback.map (hom i U) i (hom i V) i (map i φ) (𝟙 X) (𝟙 Y)
          (by simp [map_hom]) (by simp) =
      φ.left ≫ (closedFiberIso i V).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.id_comp,
      closedFiberIso_hom_fst, closedFiberIso_hom_fst_assoc,
      immersion_naturality]
  · simp only [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id,
      closedFiberIso_hom_snd, closedFiberIso_hom_snd_assoc]
    exact φ.w.symm

end AlgebraicGeometry.AlgebraicSpace.ThickeningConstruction
