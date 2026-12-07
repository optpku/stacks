module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleTopos
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Restriction to the small chart family is an equivalence with its concrete Kan inverse. -/
def smallEquivalence (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) (Type u) ≌
      Sheaf (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology X) (Type u) :=
  (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.adjunction X).toEquivalence

/-- The same chart family gives a concrete presentation of the spaces-étale topos. -/
def spaceEquivalence (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) (Type u) ≌
      Sheaf (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology X) (Type u) := by
  letI : (SpacesEtale.AtlasCharts.inclusion X).IsDenseSubsite
      (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X) :=
    SpacesEtale.AtlasCharts.dense X
  exact Functor.IsDenseSubsite.RightKanSheafification.equivalence
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)
    (SpacesEtale.AtlasCharts.inclusion X) (Type u)
    (SpacesEtale.AtlasCharts.fullyFaithful X)

/-- Actual restriction from spaces-étale sheaves to scheme charts. -/
def restriction (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) (Type u) ⥤ Sheaf (smallEtaleTopology X) (Type u) :=
  (smallEtaleToSpaces X).sheafPushforwardContinuous (Type u)
    (smallEtaleTopology X) (spacesEtaleTopology X)

/-- Extension from scheme charts uses only the small chart Kan extension. -/
def extension (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) (Type u) ⥤ Sheaf (spacesEtaleTopology X) (Type u) :=
  (smallEquivalence X).functor ⋙ (spaceEquivalence X).inverse

/-- The actual small-chart unit identifies extension of a restriction. -/
def restrictionExtensionIso (X : AlgebraicSpace S) :
    𝟭 (Sheaf (spacesEtaleTopology X) (Type u)) ≅ restriction X ⋙ extension X :=
  (spaceEquivalence X).unitIso ≪≫
    Functor.isoWhiskerRight
      (Functor.sheafPushforwardContinuousComp (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion X)
        (smallEtaleToSpaces X) (Type u) (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology X)
        (smallEtaleTopology X) (spacesEtaleTopology X)).symm
      (spaceEquivalence X).inverse ≪≫ Functor.associator _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Lift the actual chart counit through the explicit fully faithful restriction.
The preimage uses the small-chart unit and inverse functor, hence retains both
canonical counit maps and their inverse laws. -/
def extensionRestrictionIso (X : AlgebraicSpace S) :
    extension X ⋙ restriction X ≅ 𝟭 (Sheaf (smallEtaleTopology X) (Type u)) :=
  NatIso.ofComponents
    (fun N ↦ (smallEquivalence X).fullyFaithfulFunctor.preimageIso
      ((spaceEquivalence X).counitIso.app ((smallEquivalence X).functor.obj N)))
    (by
      intro N M g
      apply (smallEquivalence X).functor.map_injective
      simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.map_preimage]
      exact (spaceEquivalence X).counitIso.hom.naturality
        ((smallEquivalence X).functor.map g))

@[simp]
theorem extensionRestrictionIso_map_hom (X : AlgebraicSpace S)
    (N : Sheaf (smallEtaleTopology X) (Type u)) :
    (smallEquivalence X).functor.map ((extensionRestrictionIso X).hom.app N) =
      (spaceEquivalence X).counitIso.hom.app ((smallEquivalence X).functor.obj N) := by
  simp [extensionRestrictionIso]

@[simp]
theorem extensionRestrictionIso_map_inv (X : AlgebraicSpace S)
    (N : Sheaf (smallEtaleTopology X) (Type u)) :
    (smallEquivalence X).functor.map ((extensionRestrictionIso X).inv.app N) =
      (spaceEquivalence X).counitIso.inv.app ((smallEquivalence X).functor.obj N) := by
  simp [extensionRestrictionIso]

/-- Equivalence with explicit extension and restriction functors. -/
def siteEquivalence (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) (Type u) ≌ Sheaf (smallEtaleTopology X) (Type u) :=
  CategoryTheory.Equivalence.mk (restriction X) (extension X)
    (restrictionExtensionIso X) (extensionRestrictionIso X)

/-- Base change only needs the explicit small family of target charts. -/
def baseChange (f : X ⟶ Y) : AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.Site Y ⥤ spacesEtaleSite X :=
  AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion Y ⋙ etaleBaseChange f

instance baseChangeContinuous (f : X ⟶ Y) :
    (baseChange f).IsContinuous (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X) :=
  Functor.isContinuous_comp (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion Y) (etaleBaseChange f)
    (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology Y) (smallEtaleTopology Y) (spacesEtaleTopology X)

section LocalKan

set_option backward.isDefEq.respectTransparency false

/-- The small-index geometric functor agrees with geometric base change on
the spaces site, via the specified fibre-product comparison. -/
def baseChangeAtlasIso (f : X ⟶ Y) :
    baseChange f ≅ SpacesEtale.AtlasCharts.inclusion Y ⋙ spacesEtalePullback f :=
  Functor.isoWhiskerLeft (SmallEtale.AtlasCharts.inclusion Y) (etaleBaseChangeIso f) ≪≫
    (Functor.associator _ _ _).symm

/-- The sieve of source restrictions over which a cone lifts through a functor.
The equations retain every arrow of its diagram. -/
def coneRefinementSieve {C E : Type*} [Category* C] [Category* E]
    (B : C ⥤ E) {I : Type} [SmallCategory I]
    (D : I ⥤ C) (c : Cone (D ⋙ B)) : Sieve c.pt where
  arrows V g := ∃ (b : Cone D) (l : V ⟶ B.obj b.pt),
    ∀ i, l ≫ B.map (b.π.app i) = g ≫ c.π.app i
  downward_closed := by
    rintro V W g ⟨b, l, h⟩ k
    exact ⟨b, k ≫ l, fun i ↦
      (Category.assoc _ _ _).trans ((congrArg (fun t ↦ k ≫ t) (h i)).trans
        (Category.assoc _ _ _).symm)⟩

/-- The covering argument is categorical: lift to a preserved limit, then
pull back its dense-subsite cover. Keeping it abstract avoids expanding the
geometric fibre-product implementation during every use. -/
private theorem coneRefinementSieve_mem
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (G : C ⥤ D) (H : D ⥤ E) (B : C ⥤ E) (e : B ≅ G ⋙ H)
    (K : GrothendieckTopology D) (L : GrothendieckTopology E)
    (gff : G.FullyFaithful) [G.IsCoverDense K] (hH : CoverPreserving K L H)
    {I : Type} [SmallCategory I] (F : I ⥤ C)
    [HasLimit (F ⋙ G)] [PreservesLimit (F ⋙ G) H] (c : Cone (F ⋙ B)) :
    coneRefinementSieve B F c ∈ L c.pt := by
  letI := gff.faithful
  let c' : Cone ((F ⋙ G) ⋙ H) :=
    (Cone.postcompose (Functor.isoWhiskerLeft F e).hom).obj c
  let hc := isLimitOfPreserves H (limit.isLimit (F ⋙ G))
  let q := hc.lift c'
  have hq (i : I) : q ≫ H.map (limit.π (F ⋙ G) i) =
      c.π.app i ≫ e.hom.app (F.obj i) := hc.fac c' i
  have hcover := L.pullback_stable q
    (hH.cover_preserve (G.is_cover_of_isCoverDense K (limit (F ⋙ G))))
  apply L.superset_covering _ hcover
  rintro V g ⟨W, z, a, ⟨⟨A, l, m, hm⟩⟩, ha⟩
  let b : Cone F := {
    pt := A
    π := {
      app := fun i ↦ gff.preimage (m ≫ limit.π (F ⋙ G) i)
      naturality := by
        intro i j k
        change (𝟙 A) ≫ gff.preimage (m ≫ limit.π (F ⋙ G) j) =
          gff.preimage (m ≫ limit.π (F ⋙ G) i) ≫ F.map k
        rw [Category.id_comp]
        apply G.map_injective
        simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage,
          Category.assoc]
        exact congrArg (fun t ↦ m ≫ t) (limit.w (F ⋙ G) k).symm } }
  have hb (i : I) : G.map (b.π.app i) = m ≫ limit.π (F ⋙ G) i := gff.map_preimage _
  let r := a ≫ H.map l
  have hr : r ≫ H.map m = g ≫ q := by
    dsimp only [r]
    rw [Category.assoc, ← H.map_comp, hm]
    exact ha.symm
  refine ⟨b, r ≫ e.inv.app A, fun i ↦ ?_⟩
  apply (cancel_mono (e.hom.app (F.obj i))).mp
  calc
    ((r ≫ e.inv.app A) ≫ B.map (b.π.app i)) ≫ e.hom.app (F.obj i) =
        (r ≫ e.inv.app A) ≫ (B.map (b.π.app i) ≫ e.hom.app (F.obj i)) :=
      Category.assoc _ _ _
    _ =
        r ≫ H.map (G.map (b.π.app i)) := by
      rw [e.hom.naturality]
      simp only [Category.assoc, e.inv_hom_id_app_assoc, Functor.comp_map]
    _ = (r ≫ H.map m) ≫ H.map (limit.π (F ⋙ G) i) := by
      simp only [hb, H.map_comp, Category.assoc]
    _ = (g ≫ q) ≫ H.map (limit.π (F ⋙ G) i) := by rw [hr]
    _ = (g ≫ c.π.app i) ≫ e.hom.app (F.obj i) := by
      rw [Category.assoc, hq, Category.assoc]

/-- Local cones in the actual small target atlas over a geometric cone. -/
def kanConeSieve (f : X ⟶ Y) {I : Type} [SmallCategory I]
    (D : I ⥤ SmallEtale.AtlasCharts.Site Y) (c : Cone (D ⋙ baseChange f)) : Sieve c.pt :=
  coneRefinementSieve (baseChange f) D c

/-- Every finite geometric cone has small target-atlas cones locally. Form the
finite limit on the spaces site and pull its actual atlas cover back along the
cone lift. This includes the empty diagram. -/
theorem kanConeSieve_mem (f : X ⟶ Y) {I : Type} [SmallCategory I] [FinCategory I]
    (D : I ⥤ SmallEtale.AtlasCharts.Site Y) (c : Cone (D ⋙ baseChange f)) :
    kanConeSieve f D c ∈ spacesEtaleTopology X c.pt := by
  letI : PreservesFiniteLimits (spacesEtalePullback f) :=
    spacesEtaleGeometricPullback_preservesFiniteLimits f
  exact coneRefinementSieve_mem (SpacesEtale.AtlasCharts.inclusion Y)
    (spacesEtalePullback f) (baseChange f) (baseChangeAtlasIso f)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)
    (SpacesEtale.AtlasCharts.fullyFaithful Y) (spacesEtalePullback.coverPreserving f) D c

/-- Genuine small colimits supply the pointwise left Kan extension. -/
instance lanColimits (f : X ⟶ Y) (U : (spacesEtaleSite X)ᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (baseChange f).op U) (Type u) :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

/-- Constructed left Kan extension, with no admitted existence witness. -/
instance hasLan (f : X ⟶ Y) (P : (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u) :
    (baseChange f).op.HasLeftKanExtension P :=
  (Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (baseChange f).op P).hasLeftKanExtension

/-- Geometric inverse image uses the small-index Kan extension and genuine sheafification. -/
def inverseImage (f : X ⟶ Y) :
    Sheaf (smallEtaleTopology Y) (Type u) ⥤ Sheaf (smallEtaleTopology X) (Type u) :=
  (smallEquivalence Y).functor ⋙
    Functor.sheafPullbackConstruction.sheafPullback (baseChange f) (Type u)
      (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X) ⋙
    restriction X

/-- Finite intersections of covers on the spaces site are covering, including
the empty intersection. This uses only the topology axioms. -/
theorem finite_cover_intersection {ι : Type*} [Finite ι]
    {U : spacesEtaleSite X} (R : ι → Sieve U)
    (hR : ∀ i, R i ∈ spacesEtaleTopology X U) :
    (⨅ i, R i) ∈ spacesEtaleTopology X U := by
  classical
  letI := Fintype.ofFinite ι
  have h : ∀ s : Finset ι, s.inf R ∈ spacesEtaleTopology X U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (spacesEtaleTopology X).top_mem U
    | @insert i s hi ih =>
      simpa only [Finset.inf_insert] using
        (spacesEtaleTopology X).intersection_covering (hR i) ih
  have heq : Finset.univ.inf R = ⨅ i, R i := by
    apply le_antisymm
    · exact le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i)
    · exact Finset.le_inf fun i _ ↦ iInf_le R i
  rw [← heq]
  exact h Finset.univ

/-- A Kan representative is evaluated by the actual Kan unit and restriction
along its specified arrow; no representative is selected to define this map. -/
def kanRepresentative (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : (spacesEtaleSite X)ᵒᵖ} (a : CostructuredArrow (baseChange f).op U) :
    P.obj a.left ⟶ (((baseChange f).op.lan).obj P).obj U :=
  ((baseChange f).op.lanUnit.app P).app a.left ≫
    (((baseChange f).op.lan).obj P).map a.hom

set_option backward.isDefEq.respectTransparency false in
/-- Refining both the source and target of an index computes the same Kan
section. The equality follows from the Kan unit's naturality. -/
theorem kanRepresentative_refine (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U V : spacesEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (baseChange f).op (op U))
    (b : CostructuredArrow (baseChange f).op (op V)) (p : a.left ⟶ b.left)
    (h : (baseChange f).op.map p ≫ b.hom = a.hom ≫ g.op) :
    P.map p ≫ kanRepresentative f P b = kanRepresentative f P a ≫
      (((baseChange f).op.lan).obj P).map g.op := by
  dsimp only [kanRepresentative]
  rw [← Category.assoc, NatTrans.naturality]
  change (((baseChange f).op.lanUnit.app P).app a.left ≫
    (((baseChange f).op.lan).obj P).map ((baseChange f).op.map p)) ≫
      (((baseChange f).op.lan).obj P).map b.hom = _
  simp only [Category.assoc, ← Functor.map_comp, h]

/-- Restricting the source keeps the same target and the same section. -/
theorem kanRepresentative_restrict (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U V : spacesEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (baseChange f).op (op U)) :
    kanRepresentative f P (CostructuredArrow.mk (Y := a.left) (a.hom ≫ g.op)) =
      kanRepresentative f P a ≫ (((baseChange f).op.lan).obj P).map g.op := by
  simp only [kanRepresentative, CostructuredArrow.mk_left,
    CostructuredArrow.mk_hom_eq_self, Functor.map_comp, Category.assoc]

/-- Every section of the actual small-index Kan extension has a representative.
Joint surjectivity of a colimit cocone works without a large-coefficient
replacement or a flatness assumption. -/
theorem exists_kanRepresentative (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : (spacesEtaleSite X)ᵒᵖ)
    (s : (((baseChange f).op.lan).obj P).obj U) :
    ∃ (a : CostructuredArrow (baseChange f).op U) (x : P.obj a.left),
      kanRepresentative f P a x = s := by
  exact Types.jointly_surjective_of_isColimit
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (baseChange f).op P U) s

/-- Local availability of a Kan index, independently of any input section.
This is the extra local existence needed for the empty finite diagram. -/
def kanIndexSieve (f : X ⟶ Y) (U : spacesEtaleSite X) : Sieve U where
  arrows V _ := Nonempty (CostructuredArrow (baseChange f).op (op V))
  downward_closed := by
    rintro V W g ⟨a⟩ k
    exact ⟨CostructuredArrow.mk (Y := a.left) (a.hom ≫ k.op)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pull the actual target atlas cover back geometrically. Its local
factorizations give Kan indices even when the family of sections is empty. -/
theorem kanIndexSieve_mem (f : X ⟶ Y) (U : spacesEtaleSite X) :
    kanIndexSieve f U ∈ spacesEtaleTopology X U := by
  let T : spacesEtaleSite Y := spacesEtaleSite.self Y
  let H := spacesEtalePullback f
  let G := SpacesEtale.AtlasCharts.inclusion Y
  let R := Sieve.coverByImage G T
  let q : U ⟶ H.obj T := MorphismProperty.Over.homMk
    (pullback.lift (U.hom ≫ f) U.hom (by
      change (U.hom ≫ f) ≫ 𝟙 Y = U.hom ≫ f
      exact Category.comp_id _))
    (pullback.lift_snd _ _ _)
  have hR : R ∈ spacesEtaleTopology Y T := G.is_cover_of_isCoverDense _ T
  have hc := (spacesEtaleTopology X).pullback_stable q
    ((spacesEtalePullback.coverPreserving f).cover_preserve hR)
  apply (spacesEtaleTopology X).superset_covering _ hc
  rintro V g ⟨W, b, a, ⟨⟨i, l, m, h⟩⟩, ha⟩
  let e := (etaleBaseChangeIso f).app ((SmallEtale.AtlasCharts.inclusion Y).obj i)
  exact ⟨CostructuredArrow.mk ((a ≫ H.map l) ≫ e.inv).op⟩

/-- The covering sieve where every member of a finite family of sheafified Kan
sections has an actual Kan representative. Its members share the same source
refinement; the target indices are retained explicitly for each section. -/
def kanRepresentativeSieve (f : X ⟶ Y) {ι : Type*}
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (s : ∀ i, (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).obj (op U)) : Sieve U where
  arrows V g := ∀ i, ∃ (a : CostructuredArrow (baseChange f).op (op V))
    (x : (P i).obj a.left),
    (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
      (op V) (kanRepresentative f (P i) a x) =
        (sheafify (spacesEtaleTopology X)
          (((baseChange f).op.lan).obj (P i))).map g.op (s i)
  downward_closed := by
    intro V W g hg k i
    obtain ⟨a, x, hx⟩ := hg i
    refine ⟨CostructuredArrow.mk (Y := a.left) (a.hom ≫ k.op), x, ?_⟩
    rw [ConcreteCategory.congr_hom (kanRepresentative_restrict f (P i) k a) x]
    change (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
      (op W) ((((baseChange f).op.lan).obj (P i)).map k.op
        (kanRepresentative f (P i) a x)) = (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).map (k ≫ g).op (s i)
    rw [NatTrans.naturality_apply, hx]
    exact (ConcreteCategory.congr_hom
      ((sheafify (spacesEtaleTopology X)
        (((baseChange f).op.lan).obj (P i))).map_comp g.op k.op) (s i)).symm

/-- Finite local existence is proved by intersecting the actual image sieves
of the sheafification units, then exposing each Kan colimit representative. -/
theorem kanRepresentativeSieve_mem (f : X ⟶ Y) {ι : Type*} [Finite ι]
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (s : ∀ i, (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).obj (op U)) :
    kanRepresentativeSieve f P U s ∈ spacesEtaleTopology X U := by
  let R := fun i ↦ Presheaf.imageSieve
    (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))) (s i)
  apply (spacesEtaleTopology X).superset_covering _
    (finite_cover_intersection R fun i ↦ Presheaf.imageSieve_mem (spacesEtaleTopology X)
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))) (s i))
  intro V g hg i
  obtain ⟨t, ht⟩ := (iInf_le R i) g hg
  obtain ⟨a, x, hx⟩ := exists_kanRepresentative f (P i) (op V) t
  exact ⟨a, x, hx.symm ▸ ht⟩

/-- A simultaneous representative cover with an available target index also
in the empty case. Both constituent sieves are specified, not chosen. -/
theorem kanRepresentativeSieve_inter_index_mem (f : X ⟶ Y)
    {ι : Type*} [Finite ι]
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (s : ∀ i, (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).obj (op U)) :
    kanRepresentativeSieve f P U s ⊓ kanIndexSieve f U ∈ spacesEtaleTopology X U :=
  (spacesEtaleTopology X).intersection_covering
    (kanRepresentativeSieve_mem f P U s) (kanIndexSieve_mem f U)

/-- A family of sections represented over one shared target chart and one
shared source restriction. This retains the original coefficient universe. -/
def commonKanRepresentativeSieve (f : X ⟶ Y) {ι : Type}
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (s : ∀ i, (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).obj (op U)) : Sieve U where
  arrows V g := ∃ (a : CostructuredArrow (baseChange f).op (op V))
    (x : ∀ i, (P i).obj a.left), ∀ i,
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
        (op V) (kanRepresentative f (P i) a (x i)) =
          (sheafify (spacesEtaleTopology X)
            (((baseChange f).op.lan).obj (P i))).map g.op (s i)
  downward_closed := by
    rintro V W g ⟨a, x, hx⟩ k
    refine ⟨CostructuredArrow.mk (Y := a.left) (a.hom ≫ k.op), x, fun i ↦ ?_⟩
    rw [ConcreteCategory.congr_hom (kanRepresentative_restrict f (P i) k a) (x i)]
    change (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
      (op W) ((((baseChange f).op.lan).obj (P i)).map k.op
        (kanRepresentative f (P i) a (x i))) = (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).map (k ≫ g).op (s i)
    rw [NatTrans.naturality_apply, hx i]
    exact (ConcreteCategory.congr_hom
      ((sheafify (spacesEtaleTopology X)
        (((baseChange f).op.lan).obj (P i))).map_comp g.op k.op) (s i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Finite families of sheafified Kan sections admit a common target chart
locally. First obtain individual representatives, then use a local cone over
their finite discrete diagram. The empty diagram still supplies an index. -/
theorem commonKanRepresentativeSieve_mem (f : X ⟶ Y) {ι : Type} [Finite ι]
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (s : ∀ i, (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).obj (op U)) :
    commonKanRepresentativeSieve f P U s ∈ spacesEtaleTopology X U := by
  classical
  letI := Fintype.ofFinite ι
  apply (spacesEtaleTopology X).transitive (kanRepresentativeSieve_mem f P U s)
  intro V g hg
  choose a x hx using hg
  let D : Discrete ι ⥤ SmallEtale.AtlasCharts.Site Y :=
    Discrete.functor fun i ↦ (a i).left.unop
  let c : Cone (D ⋙ baseChange f) := {
    pt := V
    π := Discrete.natTrans fun i ↦ (a i.as).hom.unop }
  apply (spacesEtaleTopology X).superset_covering _ (kanConeSieve_mem f D c)
  rintro W k ⟨b, l, hb⟩
  let a' : CostructuredArrow (baseChange f).op (op W) :=
    CostructuredArrow.mk (Y := op b.pt) l.op
  refine ⟨a', fun i ↦ (P i).map (b.π.app ⟨i⟩).op (x i), fun i ↦ ?_⟩
  have hidx (i : ι) :
      (baseChange f).op.map (b.π.app ⟨i⟩).op ≫ a'.hom = (a i).hom ≫ k.op := by
    exact congrArg Quiver.Hom.op (hb ⟨i⟩)
  have hr := ConcreteCategory.congr_hom
    (kanRepresentative_refine f (P i) k (a i) a' (b.π.app ⟨i⟩).op (hidx i)) (x i)
  change kanRepresentative f (P i) a' ((P i).map (b.π.app ⟨i⟩).op (x i)) =
    (((baseChange f).op.lan).obj (P i)).map k.op
      (kanRepresentative f (P i) (a i) (x i)) at hr
  change (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
    (op W) _ = (sheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj (P i))).map (k ≫ g).op (s i)
  rw [hr, NatTrans.naturality_apply, hx i]
  simp only [op_comp, Functor.map_comp, types_comp_apply]
  rfl

/-- Common target representatives for sections of the actual inverse image on
the original scheme chart site. In particular this covers the empty family. -/
theorem inverseImage_commonRepresentatives_locally (f : X ⟶ Y)
    {ι : Type} [Finite ι]
    (F : ι → Sheaf (smallEtaleTopology Y) (Type u))
    (U : smallEtaleSite X)
    (s : ∀ i, ((inverseImage f).obj (F i)).obj.obj (op U)) :
    (commonKanRepresentativeSieve f
      (fun i ↦ ((smallEquivalence Y).functor.obj (F i)).obj)
      ((smallEtaleToSpaces X).obj U) s).functorPullback (smallEtaleToSpaces X) ∈
        smallEtaleTopology X U := by
  exact (smallEtaleToSpaces X).cover_lift _ _ (commonKanRepresentativeSieve_mem f _ _ s)

/-- The same simultaneous representative cover on the original scheme site,
for the actual `Type u` inverse image and its actual input sheaves. -/
theorem inverseImage_representatives_locally (f : X ⟶ Y)
    {ι : Type*} [Finite ι]
    (F : ι → Sheaf (smallEtaleTopology Y) (Type u))
    (U : smallEtaleSite X)
    (s : ∀ i, ((inverseImage f).obj (F i)).obj.obj (op U)) :
    ((kanRepresentativeSieve f (fun i ↦ ((smallEquivalence Y).functor.obj (F i)).obj)
      ((smallEtaleToSpaces X).obj U) s ⊓
        kanIndexSieve f ((smallEtaleToSpaces X).obj U)).functorPullback
          (smallEtaleToSpaces X)) ∈ smallEtaleTopology X U := by
  exact (smallEtaleToSpaces X).cover_lift _ _
    (kanRepresentativeSieve_inter_index_mem f _ _ s)

/-- Finitely many equalities of Kan sections that hold after sheafification
hold simultaneously in the Kan presheaves on a further covering sieve. -/
theorem kan_equalities_locally (f : X ⟶ Y) {ι : Type*} [Finite ι]
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (x y : ∀ i, (((baseChange f).op.lan).obj (P i)).obj (op U))
    (h : ∀ i,
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
        (op U) (x i) =
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app
        (op U) (y i)) :
    (⨅ i, Presheaf.equalizerSieve (F := ((baseChange f).op.lan).obj (P i))
      (x i) (y i)) ∈ spacesEtaleTopology X U := by
  apply finite_cover_intersection
  intro i
  exact Presheaf.equalizerSieve_mem (spacesEtaleTopology X)
    (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i)))
    (x i) (y i) (h i)

/-- Equality witnessed on an actual common target index, after restriction of
the source. Unlike equality in the Kan colimit this exposes the two target
refinements and the equality of original presheaf sections. -/
def kanEqualizerSieve (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : spacesEtaleSite X}
    (a b : CostructuredArrow (baseChange f).op (op U))
    (x : P.obj a.left) (y : P.obj b.left) : Sieve U where
  arrows V g := ∃ (c : CostructuredArrow (baseChange f).op (op V))
    (p : a.left ⟶ c.left) (q : b.left ⟶ c.left),
    (baseChange f).op.map p ≫ c.hom = a.hom ≫ g.op ∧
    (baseChange f).op.map q ≫ c.hom = b.hom ≫ g.op ∧ P.map p x = P.map q y
  downward_closed := by
    rintro V W g ⟨c, p, q, hp, hq, he⟩ k
    refine ⟨CostructuredArrow.mk (Y := c.left) (c.hom ≫ k.op), p, q, ?_, ?_, he⟩
    · simpa only [CostructuredArrow.mk_hom_eq_self, Category.assoc, op_comp] using
        congrArg (fun t ↦ t ≫ k.op) hp
    · simpa only [CostructuredArrow.mk_hom_eq_self, Category.assoc, op_comp] using
        congrArg (fun t ↦ t ≫ k.op) hq

set_option backward.isDefEq.respectTransparency false in
/-- Local equality of representatives is transitive. The geometric common
refinement is a cone over the cospan through the middle representative. -/
theorem kanEqualizerSieve_trans (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : spacesEtaleSite X}
    (a b c : CostructuredArrow (baseChange f).op (op U))
    (x : P.obj a.left) (y : P.obj b.left) (z : P.obj c.left)
    (hxy : kanEqualizerSieve f P a b x y ∈ spacesEtaleTopology X U)
    (hyz : kanEqualizerSieve f P b c y z ∈ spacesEtaleTopology X U) :
    kanEqualizerSieve f P a c x z ∈ spacesEtaleTopology X U := by
  apply (spacesEtaleTopology X).transitive
    ((spacesEtaleTopology X).intersection_covering hxy hyz)
  rintro V g ⟨⟨d, p, q, hp, hq, he⟩, ⟨e, r, t, hr, ht, he'⟩⟩
  let D := cospan q.unop r.unop
  have hw : d.hom.unop ≫ (baseChange f).map q.unop =
      e.hom.unop ≫ (baseChange f).map r.unop :=
    congrArg Quiver.Hom.unop (hq.trans hr.symm)
  let c₀ : PullbackCone ((baseChange f).map q.unop) ((baseChange f).map r.unop) :=
    PullbackCone.mk d.hom.unop e.hom.unop hw
  let c' : Cone (D ⋙ baseChange f) :=
    (Cone.postcompose (cospanCompIso (baseChange f) q.unop r.unop).inv).obj c₀
  apply (spacesEtaleTopology X).superset_covering _ (kanConeSieve_mem f D c')
  rintro W k ⟨v, l, hv⟩
  let v' : CostructuredArrow (baseChange f).op (op W) :=
    CostructuredArrow.mk (Y := op v.pt) l.op
  let α := (v.π.app WalkingCospan.left).op
  let β := (v.π.app WalkingCospan.right).op
  have hvL : l ≫ (baseChange f).map (v.π.app WalkingCospan.left) =
      k ≫ d.hom.unop := by
    have h := hv WalkingCospan.left
    change l ≫ (baseChange f).map (v.π.app WalkingCospan.left) =
      k ≫ (d.hom.unop ≫ 𝟙 _) at h
    exact h.trans (congrArg (fun t ↦ k ≫ t) (Category.comp_id _))
  have hvR : l ≫ (baseChange f).map (v.π.app WalkingCospan.right) =
      k ≫ e.hom.unop := by
    have h := hv WalkingCospan.right
    change l ≫ (baseChange f).map (v.π.app WalkingCospan.right) =
      k ≫ (e.hom.unop ≫ 𝟙 _) at h
    exact h.trans (congrArg (fun t ↦ k ≫ t) (Category.comp_id _))
  have hα : (baseChange f).op.map α ≫ v'.hom = d.hom ≫ k.op := by
    exact congrArg Quiver.Hom.op hvL
  have hβ : (baseChange f).op.map β ≫ v'.hom = e.hom ≫ k.op := by
    exact congrArg Quiver.Hom.op hvR
  have hmid : q ≫ α = r ≫ β := by
    exact congrArg Quiver.Hom.op
      ((v.w WalkingCospan.Hom.inl).trans (v.w WalkingCospan.Hom.inr).symm)
  refine ⟨v', p ≫ α, t ≫ β, ?_, ?_, ?_⟩
  · rw [(baseChange f).op.map_comp, Category.assoc, hα, ← Category.assoc, hp]
    simp only [op_comp, Category.assoc]
  · rw [(baseChange f).op.map_comp, Category.assoc, hβ, ← Category.assoc, ht]
    simp only [op_comp, Category.assoc]
  · have hemid : P.map α (P.map q y) = P.map β (P.map r y) := by
      calc
        P.map α (P.map q y) = P.map (q ≫ α) y :=
          (ConcreteCategory.congr_hom (P.map_comp q α) y).symm
        _ = P.map (r ≫ β) y := ConcreteCategory.congr_hom (congrArg P.map hmid) y
        _ = P.map β (P.map r y) := ConcreteCategory.congr_hom (P.map_comp r β) y
    change P.map (p ≫ α) x = P.map (t ≫ β) z
    calc
      P.map (p ≫ α) x = P.map α (P.map p x) :=
        ConcreteCategory.congr_hom (P.map_comp p α) x
      _ = P.map α (P.map q y) := congrArg (P.map α) he
      _ = P.map β (P.map r y) := hemid
      _ = P.map β (P.map t z) := congrArg (P.map β) he'
      _ = P.map (t ≫ β) z := (ConcreteCategory.congr_hom (P.map_comp t β) z).symm

set_option backward.isDefEq.respectTransparency false in
/-- A finite zigzag of Kan representatives can be replaced locally by a
single common target on which the original sections are equal. -/
theorem kanEqualizerSieve_mem_of_zigzag (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    (U : spacesEtaleSite X)
    (s t : Σ a : CostructuredArrow (baseChange f).op (op U), P.obj a.left)
    (h : Relation.EqvGen
      (CostructuredArrow.proj (baseChange f).op (op U) ⋙ P).ColimitTypeRel s t) :
    kanEqualizerSieve f P s.1 t.1 s.2 t.2 ∈ spacesEtaleTopology X U := by
  induction h with
  | rel s t h =>
    obtain ⟨m, hm⟩ := h
    apply (spacesEtaleTopology X).superset_covering _ ((spacesEtaleTopology X).top_mem U)
    intro V g _
    refine ⟨CostructuredArrow.mk (Y := t.1.left) (t.1.hom ≫ g.op), m.left, 𝟙 _, ?_, ?_, ?_⟩
    · simpa only [CostructuredArrow.mk_hom_eq_self, Category.assoc] using
        congrArg (fun k ↦ k ≫ g.op) (CostructuredArrow.w m)
    · change (baseChange f).op.map (𝟙 t.1.left) ≫ (t.1.hom ≫ g.op) = _
      rw [(baseChange f).op.map_id]
      exact Category.id_comp _
    · change P.map m.left s.2 = P.map (𝟙 t.1.left) t.2
      rw [P.map_id]
      exact hm.symm
  | refl s =>
    apply (spacesEtaleTopology X).superset_covering _ ((spacesEtaleTopology X).top_mem U)
    intro V g _
    refine ⟨CostructuredArrow.mk (Y := s.1.left) (s.1.hom ≫ g.op), 𝟙 _, 𝟙 _, ?_, ?_, rfl⟩
    · change (baseChange f).op.map (𝟙 s.1.left) ≫ (s.1.hom ≫ g.op) = _
      rw [(baseChange f).op.map_id]
      exact Category.id_comp _
    · change (baseChange f).op.map (𝟙 s.1.left) ≫ (s.1.hom ≫ g.op) = _
      rw [(baseChange f).op.map_id]
      exact Category.id_comp _
  | symm s t h ih =>
    apply (spacesEtaleTopology X).superset_covering _ ih
    rintro V g ⟨v, p, q, hp, hq, he⟩
    exact ⟨v, q, p, hq, hp, he.symm⟩
  | trans s t v h₁ h₂ ih₁ ih₂ =>
    exact kanEqualizerSieve_trans f P s.1 t.1 v.1 s.2 t.2 v.2 ih₁ ih₂

/-- Equality in the actual Kan colimit is locally witnessed by equality of
the original sections at an actual common target index. -/
theorem kanEqualizerSieve_mem (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : spacesEtaleSite X}
    (a b : CostructuredArrow (baseChange f).op (op U))
    (x : P.obj a.left) (y : P.obj b.left)
    (h : kanRepresentative f P a x = kanRepresentative f P b y) :
    kanEqualizerSieve f P a b x y ∈ spacesEtaleTopology X U := by
  let e := (baseChange f).op.leftKanExtensionObjIsoColimit P (op U)
  have ha := ConcreteCategory.congr_hom
    (Functor.ι_leftKanExtensionObjIsoColimit_hom (baseChange f).op P (op U) a) x
  have hb := ConcreteCategory.congr_hom
    (Functor.ι_leftKanExtensionObjIsoColimit_hom (baseChange f).op P (op U) b) y
  apply kanEqualizerSieve_mem_of_zigzag f P U ⟨a, x⟩ ⟨b, y⟩
  exact Types.colimit_eq (ha.symm.trans ((congrArg e.hom h).trans hb))

/-- Finite Kan equalities are simultaneously witnessed by actual target
refinements and equalities of original sections on a single further cover. -/
theorem finite_kanEqualizerSieve_mem (f : X ⟶ Y) {ι : Type*} [Finite ι]
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : spacesEtaleSite X}
    (a b : ∀ i, CostructuredArrow (baseChange f).op (op U))
    (x : ∀ i, (P i).obj (a i).left) (y : ∀ i, (P i).obj (b i).left)
    (h : ∀ i, kanRepresentative f (P i) (a i) (x i) =
      kanRepresentative f (P i) (b i) (y i)) :
    (⨅ i, kanEqualizerSieve f (P i) (a i) (b i) (x i) (y i)) ∈
      spacesEtaleTopology X U :=
  finite_cover_intersection _ fun i ↦ kanEqualizerSieve_mem f (P i) (a i) (b i) _ _ (h i)

/-- Equality after sheafification is locally an equality of original sections
on a common target, by local injectivity of the actual small-coefficient unit
followed by the Kan zigzag refinement theorem. -/
theorem sheafified_kanEqualizerSieve_mem (f : X ⟶ Y)
    (P : (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : spacesEtaleSite X}
    (a b : CostructuredArrow (baseChange f).op (op U))
    (x : P.obj a.left) (y : P.obj b.left)
    (h : (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj P)).app (op U)
        (kanRepresentative f P a x) =
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj P)).app (op U)
        (kanRepresentative f P b y)) :
    kanEqualizerSieve f P a b x y ∈ spacesEtaleTopology X U := by
  apply (spacesEtaleTopology X).transitive
    (Presheaf.equalizerSieve_mem (spacesEtaleTopology X)
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj P)) _ _ h)
  intro V g hg
  let a' : CostructuredArrow (baseChange f).op (op V) :=
    CostructuredArrow.mk (Y := a.left) (a.hom ≫ g.op)
  let b' : CostructuredArrow (baseChange f).op (op V) :=
    CostructuredArrow.mk (Y := b.left) (b.hom ≫ g.op)
  have he : kanRepresentative f P a' x = kanRepresentative f P b' y :=
    (ConcreteCategory.congr_hom (kanRepresentative_restrict f P g a) x).trans
      (hg.trans (ConcreteCategory.congr_hom (kanRepresentative_restrict f P g b) y).symm)
  apply (spacesEtaleTopology X).superset_covering _ (kanEqualizerSieve_mem f P a' b' x y he)
  rintro W k ⟨v, p, q, hp, hq, hv⟩
  refine ⟨v, p, q, ?_, ?_, hv⟩
  · simpa only [a', CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self,
      op_comp, Category.assoc] using hp
  · simpa only [b', CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self,
      op_comp, Category.assoc] using hq

/-- Finitely many sheafified representative equalities hold simultaneously on
a further cover, with actual target refinements and original-section equations. -/
theorem finite_sheafified_kanEqualizerSieve_mem (f : X ⟶ Y) {ι : Type*} [Finite ι]
    (P : ι → (SmallEtale.AtlasCharts.Site Y)ᵒᵖ ⥤ Type u)
    {U : spacesEtaleSite X}
    (a b : ∀ i, CostructuredArrow (baseChange f).op (op U))
    (x : ∀ i, (P i).obj (a i).left) (y : ∀ i, (P i).obj (b i).left)
    (h : ∀ i,
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app (op U)
        (kanRepresentative f (P i) (a i) (x i)) =
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj (P i))).app (op U)
        (kanRepresentative f (P i) (b i) (y i))) :
    (⨅ i, kanEqualizerSieve f (P i) (a i) (b i) (x i) (y i)) ∈
      spacesEtaleTopology X U :=
  finite_cover_intersection _ fun i ↦
    sheafified_kanEqualizerSieve_mem f (P i) (a i) (b i) _ _ (h i)

/-- The actual section of `inverseImage f F` supplied by a specified Kan
representative, using its Kan unit followed by its sheafification unit. -/
def inverseImageRepresentative (f : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) (Type u)) {U : smallEtaleSite X}
    (a : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj U))) :
    ((smallEquivalence Y).functor.obj F).obj.obj a.left ⟶
      ((inverseImage f).obj F).obj.obj (op U) :=
  kanRepresentative f ((smallEquivalence Y).functor.obj F).obj a ≫
    (toSheafify (spacesEtaleTopology X)
      (((baseChange f).op.lan).obj ((smallEquivalence Y).functor.obj F).obj)).app
        (op ((smallEtaleToSpaces X).obj U))

/-- On the original scheme site, finitely many equalities of representatives
in the actual `Type u` inverse image admit simultaneous further refinements
on which their original chart sections are equal. -/
theorem inverseImage_representativeEqualities_locally (f : X ⟶ Y)
    {ι : Type*} [Finite ι] (F : ι → Sheaf (smallEtaleTopology Y) (Type u))
    {U : smallEtaleSite X}
    (a b : ∀ i, CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj U)))
    (x : ∀ i, ((smallEquivalence Y).functor.obj (F i)).obj.obj (a i).left)
    (y : ∀ i, ((smallEquivalence Y).functor.obj (F i)).obj.obj (b i).left)
    (h : ∀ i, inverseImageRepresentative f (F i) (a i) (x i) =
      inverseImageRepresentative f (F i) (b i) (y i)) :
    (⨅ i, kanEqualizerSieve f ((smallEquivalence Y).functor.obj (F i)).obj
      (a i) (b i) (x i) (y i)).functorPullback (smallEtaleToSpaces X) ∈
        smallEtaleTopology X U := by
  exact (smallEtaleToSpaces X).cover_lift _ _
    (finite_sheafified_kanEqualizerSieve_mem f
      (fun i ↦ ((smallEquivalence Y).functor.obj (F i)).obj) a b x y h)


/-- Representatives commute with maps of the input sheaf. -/
theorem inverseImageRepresentative_naturality (f : X ⟶ Y)
    {F G : Sheaf (smallEtaleTopology Y) (Type u)} (h : F ⟶ G)
    {U : smallEtaleSite X}
    (a : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj U))) :
    (((smallEquivalence Y).functor.map h).hom.app a.left) ≫
        inverseImageRepresentative f G a =
      inverseImageRepresentative f F a ≫ ((inverseImage f).map h).hom.app (op U) := by
  let P := ((smallEquivalence Y).functor.obj F).obj
  let Q := ((smallEquivalence Y).functor.obj G).obj
  let t : P ⟶ Q := ((smallEquivalence Y).functor.map h).hom
  have hu : t.app a.left ≫ ((baseChange f).op.lanUnit.app Q).app a.left =
      ((baseChange f).op.lanUnit.app P).app a.left ≫
        (((baseChange f).op.lan).map t).app ((baseChange f).op.obj a.left) :=
    congrArg (fun k ↦ k.app a.left) ((baseChange f).op.lanUnit.naturality t)
  have hs : (((baseChange f).op.lan).map t).app _ ≫
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj Q)).app
        (op ((smallEtaleToSpaces X).obj U)) =
      (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj P)).app _ ≫
        (sheafifyMap (spacesEtaleTopology X) (((baseChange f).op.lan).map t)).app _ :=
    congrArg (fun k ↦ k.app (op ((smallEtaleToSpaces X).obj U)))
      (toSheafify_naturality (spacesEtaleTopology X) (((baseChange f).op.lan).map t))
  have hn := (((baseChange f).op.lan).map t).naturality a.hom
  change t.app a.left ≫
      ((((baseChange f).op.lanUnit.app Q).app a.left ≫
        (((baseChange f).op.lan).obj Q).map a.hom) ≫
          (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj Q)).app _) =
    ((((baseChange f).op.lanUnit.app P).app a.left ≫
      (((baseChange f).op.lan).obj P).map a.hom) ≫
        (toSheafify (spacesEtaleTopology X) (((baseChange f).op.lan).obj P)).app _) ≫
      (sheafifyMap (spacesEtaleTopology X) (((baseChange f).op.lan).map t)).app _
  rw [← Category.assoc, ← Category.assoc, hu]
  simp only [Category.assoc]
  rw [← Category.assoc ((((baseChange f).op.lan).map t).app _), ← hn]
  simp only [Category.assoc]
  rw [hs]

/-- Refining a representative computes restriction of its sheafified section. -/
theorem inverseImageRepresentative_refine (f : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology Y) (Type u)) {U V : smallEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj U)))
    (b : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj V)))
    (p : a.left ⟶ b.left)
    (hp : (baseChange f).op.map p ≫ b.hom = a.hom ≫ ((smallEtaleToSpaces X).map g).op) :
    ((smallEquivalence Y).functor.obj F).obj.map p ≫ inverseImageRepresentative f F b =
      inverseImageRepresentative f F a ≫ ((inverseImage f).obj F).obj.map g.op := by
  dsimp only [inverseImageRepresentative]
  rw [← Category.assoc, kanRepresentative_refine f _ _ a b p hp, Category.assoc]
  rw [NatTrans.naturality]
  rfl

/-- One target refinement witnesses all equations in a finite family. In
particular the common arrow is retained even for an empty family. -/
def commonRepresentativeEqualizerSieve (f : X ⟶ Y) {ι : Type}
    (F : ι → Sheaf (smallEtaleTopology Y) (Type u)) {U : smallEtaleSite X}
    (a : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj U)))
    (x y : ∀ i, ((smallEquivalence Y).functor.obj (F i)).obj.obj a.left) : Sieve U where
  arrows V g := ∃ (b : CostructuredArrow (baseChange f).op
      (op ((smallEtaleToSpaces X).obj V))) (p : a.left ⟶ b.left),
    (baseChange f).op.map p ≫ b.hom = a.hom ≫ ((smallEtaleToSpaces X).map g).op ∧
      ∀ i, ((smallEquivalence Y).functor.obj (F i)).obj.map p (x i) =
        ((smallEquivalence Y).functor.obj (F i)).obj.map p (y i)
  downward_closed := by
    rintro V W g ⟨b, p, hp, he⟩ k
    refine ⟨CostructuredArrow.mk (Y := b.left)
      (b.hom ≫ ((smallEtaleToSpaces X).map k).op), p, ?_, he⟩
    simpa only [CostructuredArrow.mk_hom_eq_self, Functor.map_comp, op_comp,
      Category.assoc] using congrArg (fun t ↦ t ≫ ((smallEtaleToSpaces X).map k).op) hp

/-- Equalities of representatives at one index hold at one further target
index locally. The finite multispan includes both witness arrows into the
original chart, so its cone equalizes them rather than merely refining objects. -/
theorem commonRepresentativeEqualizerSieve_mem (f : X ⟶ Y) {ι : Type} [Finite ι]
    (F : ι → Sheaf (smallEtaleTopology Y) (Type u)) {U : smallEtaleSite X}
    (a : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj U)))
    (x y : ∀ i, ((smallEquivalence Y).functor.obj (F i)).obj.obj a.left)
    (h : ∀ i, inverseImageRepresentative f (F i) a (x i) =
      inverseImageRepresentative f (F i) a (y i)) :
    commonRepresentativeEqualizerSieve f F a x y ∈ smallEtaleTopology X U := by
  classical
  letI := Fintype.ofFinite ι
  apply (smallEtaleTopology X).transitive
    (inverseImage_representativeEqualities_locally f F (fun _ ↦ a) (fun _ ↦ a) x y h)
  intro V g hg
  have hi (i : ι) := (iInf_le (fun i ↦ kanEqualizerSieve f
    ((smallEquivalence Y).functor.obj (F i)).obj a a (x i) (y i)) i)
      ((smallEtaleToSpaces X).map g) hg
  choose c p q hp hq he using hi
  let M : MultispanShape := { L := ι, R := Unit, fst := fun _ ↦ (), snd := fun _ ↦ () }
  let d : MultispanIndex M (SmallEtale.AtlasCharts.Site Y) := {
    left := fun i ↦ (c i).left.unop
    right := fun _ ↦ a.left.unop
    fst := fun i ↦ (p i).unop
    snd := fun i ↦ (q i).unop }
  let D := d.multispan
  let c₀ : Cone (D ⋙ baseChange f) := {
    pt := (smallEtaleToSpaces X).obj V
    π := {
      app := fun j ↦ match j with
        | .left i => (c i).hom.unop
        | .right _ => (smallEtaleToSpaces X).map g ≫ a.hom.unop
      naturality := by
        rintro i j k
        cases k with
        | id =>
            cases i <;>
              change (𝟙 _) ≫ _ = _ ≫ (baseChange f).map (𝟙 _)
            all_goals rw [(baseChange f).map_id, Category.id_comp, Category.comp_id]
        | fst i => exact (Category.id_comp _).trans (congrArg Quiver.Hom.unop (hp i)).symm
        | snd i => exact (Category.id_comp _).trans (congrArg Quiver.Hom.unop (hq i)).symm } }
  have hc : (kanConeSieve f D c₀).functorPullback (smallEtaleToSpaces X) ∈
      smallEtaleTopology X V :=
    (smallEtaleToSpaces X).cover_lift _ _ (kanConeSieve_mem f D c₀)
  apply (smallEtaleTopology X).superset_covering _ hc
  rintro W k ⟨b, l, hb⟩
  let b' : CostructuredArrow (baseChange f).op (op ((smallEtaleToSpaces X).obj W)) :=
    CostructuredArrow.mk (Y := op b.pt) l.op
  let r := (b.π.app (.right ())).op
  have hr : (baseChange f).op.map r ≫ b'.hom =
      a.hom ≫ ((smallEtaleToSpaces X).map (k ≫ g)).op := by
    have hbR : l ≫ (baseChange f).map (b.π.app (.right ())) =
        (smallEtaleToSpaces X).map k ≫ ((smallEtaleToSpaces X).map g ≫ a.hom.unop) :=
      hb (.right ())
    have hr₀ := congrArg Quiver.Hom.op hbR
    change (baseChange f).op.map r ≫ b'.hom =
      a.hom ≫ ((smallEtaleToSpaces X).map g).op ≫ ((smallEtaleToSpaces X).map k).op at hr₀
    simpa only [Functor.map_comp, op_comp, Category.assoc] using hr₀
  refine ⟨b', r, hr, fun i ↦ ?_⟩
  let t := (b.π.app (.left i)).op
  have hpr : p i ≫ t = r := by
    have hw := b.w (WalkingMultispan.Hom.fst i)
    change b.π.app (.left i) ≫ (p i).unop = b.π.app (.right ()) at hw
    exact congrArg Quiver.Hom.op hw
  have hqr : q i ≫ t = r := by
    have hw := b.w (WalkingMultispan.Hom.snd i)
    change b.π.app (.left i) ≫ (q i).unop = b.π.app (.right ()) at hw
    exact congrArg Quiver.Hom.op hw
  calc
    _ = ((smallEquivalence Y).functor.obj (F i)).obj.map t
        (((smallEquivalence Y).functor.obj (F i)).obj.map (p i) (x i)) := by
      exact (congrArg (fun m ↦ ((smallEquivalence Y).functor.obj (F i)).obj.map m (x i))
        hpr.symm).trans (ConcreteCategory.congr_hom
          (((smallEquivalence Y).functor.obj (F i)).obj.map_comp (p i) t) (x i))
    _ = ((smallEquivalence Y).functor.obj (F i)).obj.map t
        (((smallEquivalence Y).functor.obj (F i)).obj.map (q i) (y i)) := by rw [he i]
    _ = _ :=
      (ConcreteCategory.congr_hom
        (((smallEquivalence Y).functor.obj (F i)).obj.map_comp (q i) t) (y i)).symm.trans
          (congrArg (fun m ↦ ((smallEquivalence Y).functor.obj (F i)).obj.map m (y i)) hqr)

end LocalKan

/-- Direct image uses restriction and right Kan extension on the same actual small charts. -/
def directImage (f : X ⟶ Y) :
    Sheaf (smallEtaleTopology X) (Type u) ⥤ Sheaf (smallEtaleTopology Y) (Type u) :=
  extension X ⋙ (etaleBaseChange f).sheafPushforwardContinuous (Type u)
    (smallEtaleTopology Y) (spacesEtaleTopology X)

/-- Evaluate extended sections along an actual scheme chart over a spaces-étale object. -/
def extensionEvaluation (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) (Type u))
    {W : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) :
    ((extension X).obj Q).obj.obj (op W) ⟶ Q.obj.obj (op U) :=
  ((extension X).obj Q).obj.map a.op ≫
    ((extensionRestrictionIso X).hom.app Q).hom.app (op U)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation along a scheme chart commutes with restriction to a further chart. -/
theorem extensionEvaluation_restrict (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u))
    {W : spacesEtaleSite X} {U V : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) (b : V ⟶ U) :
    extensionEvaluation X Q ((smallEtaleToSpaces X).map b ≫ a) =
      extensionEvaluation X Q a ≫ Q.obj.map b.op := by
  dsimp only [extensionEvaluation]
  rw [op_comp, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  exact ((extensionRestrictionIso X).hom.app Q).hom.naturality b.op

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of an extended sheaf on a scheme chart is natural in the sheaf. -/
theorem extensionEvaluation_naturality (X : AlgebraicSpace S)
    {M N : Sheaf (smallEtaleTopology X) (Type u)} (h : M ⟶ N)
    {W : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) :
    ((extension X).map h).hom.app (op W) ≫
        extensionEvaluation X N a =
      extensionEvaluation X M a ≫ h.hom.app (op U) := by
  let t := (extensionRestrictionIso X).hom
  have ht := congrArg (fun k ↦ k.hom.app (op U)) (t.naturality h)
  change ((extension X).map h).hom.app
      (op ((smallEtaleToSpaces X).obj U)) ≫ (t.app N).hom.app (op U) =
    (t.app M).hom.app (op U) ≫ h.hom.app (op U) at ht
  dsimp only [extensionEvaluation]
  calc
    _ = (((extension X).obj M).obj.map a.op ≫
        ((extension X).map h).hom.app (op ((smallEtaleToSpaces X).obj U))) ≫
        (t.app N).hom.app (op U) := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ k ≫ (t.app N).hom.app (op U))
        (((extension X).map h).hom.naturality a.op).symm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ ((extension X).obj M).obj.map a.op ≫ k) ht

/-- Evaluation commutes with restriction of the target spaces-étale object. -/
theorem extensionEvaluation_comp (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u))
    {W W' : spacesEtaleSite X} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ W) (b : W ⟶ W') :
    extensionEvaluation X Q (a ≫ b) =
      ((extension X).obj Q).obj.map b.op ≫ extensionEvaluation X Q a := by
  simp only [extensionEvaluation, op_comp, Functor.map_comp, Category.assoc]

/-- An actual étale square gives its universal arrow into the geometric fibre product. -/
def squareArrow (f : X ⟶ Y) (sq : EtaleSquare f) :
    (smallEtaleToSpaces X).obj sq.left ⟶ (etaleBaseChange f).obj sq.right :=
  MorphismProperty.Over.homMk
    (Limits.pullback.lift (f := homFunctor f) (g := homFunctor sq.right.hom)
      sq.left.hom (ofOverMap sq.map) sq.w)
    (Limits.pullback.lift_fst (f := homFunctor f) (g := homFunctor sq.right.hom) _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The small-chart extension forms a cone of actual evaluations on all scheme charts. -/
def allChartCone (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) (Type u))
    (W : spacesEtaleSite X) :
    Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj) where
  pt := ((extension X).obj Q).obj.obj (op W)
  π :=
    { app := fun a ↦ extensionEvaluation X Q a.hom.unop
      naturality := by
        intro a b g
        change extensionEvaluation X Q b.hom.unop =
          extensionEvaluation X Q a.hom.unop ≫ Q.obj.map g.right
        have h : (smallEtaleToSpaces X).map g.right.unop ≫ a.hom.unop =
            b.hom.unop := congrArg Quiver.Hom.unop (StructuredArrow.w g)
        rw [← h]
        exact extensionEvaluation_restrict X Q a.hom.unop g.right.unop }

set_option backward.isDefEq.respectTransparency false in
/-- A cone on all scheme charts restricts to the specified small chart family. -/
def restrictChartCone (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) (Type u))
    (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj)) :
    Cone (StructuredArrow.proj (op W) (SpacesEtale.AtlasCharts.inclusion X).op ⋙
      ((smallEquivalence X).functor.obj Q).obj) where
  pt := c.pt
  π :=
    { app := fun a ↦ c.π.app
        (StructuredArrow.mk (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom)
      naturality := by
        intro a b g
        let h :
            StructuredArrow.mk
                (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom ⟶
              StructuredArrow.mk
                (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj b.right.unop)) b.hom :=
          StructuredArrow.homMk (T := (smallEtaleToSpaces X).op)
            ((SmallEtale.AtlasCharts.inclusion X).op.map g.right)
            (by exact StructuredArrow.w g)
        exact c.π.naturality h }

/-- Lift a full scheme-chart cone by its actual small-chart limit lift. -/
def allChartLift (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) (Type u))
    (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj)) :
    c.pt ⟶ (allChartCone X Q W).pt :=
  limit.lift _ (restrictChartCone X Q W c) ≫
    ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
      ((smallEquivalence X).functor.obj Q).obj (op W)).inv

set_option backward.isDefEq.respectTransparency false in
/-- On the stored affine charts, evaluation is the actual Kan limit projection. -/
theorem extensionEvaluation_atlas (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : spacesEtaleSite X)
    (a : StructuredArrow (op W) (SpacesEtale.AtlasCharts.inclusion X).op) :
    extensionEvaluation X Q a.hom.unop =
      ((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((smallEquivalence X).functor.obj Q).obj (op W)).hom ≫ limit.π _ a := by
  rw [Functor.ranObjObjIsoLimit_hom_π]
  dsimp only [extensionEvaluation]
  congr 1
  have h := congrArg (fun g ↦ g.hom.app a.right)
    (extensionRestrictionIso_map_hom X Q)
  change _ = (((SpacesEtale.AtlasCharts.adjunction X).counit.app
    ((smallEquivalence X).functor.obj Q)).hom.app a.right) at h
  rw [SpacesEtale.AtlasCharts.adjunction,
    Functor.sheafAdjunctionCocontinuous_counit_app_hom,
    Functor.ranAdjunction_counit] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The specified lift computes the supplied cone on each stored affine chart. -/
theorem allChartLift_fac_atlas (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj))
    (a : StructuredArrow (op W) (SpacesEtale.AtlasCharts.inclusion X).op) :
    allChartLift X Q W c ≫ extensionEvaluation X Q a.hom.unop =
      (restrictChartCone X Q W c).π.app a := by
  rw [extensionEvaluation_atlas]
  simp [allChartLift]

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf extension's universal property has the specified lift, with uniqueness by descent. -/
def allChartIsLimit (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) (Type u))
    (W : spacesEtaleSite X) : IsLimit (allChartCone X Q W) where
  lift := allChartLift X Q W
  fac := by
    intro c a
    apply ConcreteCategory.hom_ext
    intro x
    apply Functor.IsCoverDense.ext (SmallEtale.AtlasCharts.inclusion X) Q a.right.unop
    intro V b
    have hn := ConcreteCategory.congr_hom (extensionEvaluation_restrict X Q a.hom.unop b) (allChartLift X Q W c x)
    let d : StructuredArrow (op W) (SpacesEtale.AtlasCharts.inclusion X).op :=
      StructuredArrow.mk ((smallEtaleToSpaces X).map b ≫ a.hom.unop).op
    have hf := ConcreteCategory.congr_hom (allChartLift_fac_atlas X Q W c d) x
    let g : a ⟶ StructuredArrow.mk
        (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj V))
        ((smallEtaleToSpaces X).map b ≫ a.hom.unop).op :=
      StructuredArrow.homMk b.op (by simp)
    have hc := ConcreteCategory.congr_hom (c.π.naturality g) x
    exact hn.symm.trans (hf.trans hc)
  uniq := by
    intro c m hm
    apply (cancel_mono (((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
      ((smallEquivalence X).functor.obj Q).obj (op W)).hom)).mp
    apply limit.hom_ext
    intro a
    rw [Category.assoc, Category.assoc, ← extensionEvaluation_atlas]
    exact (hm (StructuredArrow.mk
      (Y := op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)) a.hom)).trans
        (allChartLift_fac_atlas X Q W c a).symm

/-- The specified lift computes the supplied cone on every scheme chart. -/
theorem allChartLift_fac (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj))
    (a : StructuredArrow (op W) (smallEtaleToSpaces X).op) :
    allChartLift X Q W c ≫ extensionEvaluation X Q a.hom.unop = c.π.app a :=
  (allChartIsLimit X Q W).fac c a

/-- All scheme-chart projections uniquely determine the specified lift. -/
theorem allChartLift_uniq (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : spacesEtaleSite X)
    (c : Cone (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj))
    (m : c.pt ⟶ (allChartCone X Q W).pt)
    (hm : ∀ a : StructuredArrow (op W) (smallEtaleToSpaces X).op,
      m ≫ extensionEvaluation X Q a.hom.unop = c.π.app a) :
    m = allChartLift X Q W c :=
  (allChartIsLimit X Q W).uniq c m hm

/-- Existence of the full chart limit is witnessed by this explicit cone and lift. -/
def allChartHasLimit (X : AlgebraicSpace S) (Q : Sheaf (smallEtaleTopology X) (Type u))
    (W : spacesEtaleSite X) :
    HasLimit (StructuredArrow.proj (op W) (smallEtaleToSpaces X).op ⋙ Q.obj) :=
  ⟨⟨⟨allChartCone X Q W, allChartIsLimit X Q W⟩⟩⟩

/-- Unwind the small target chart restriction in the composite right adjoint. -/
def rightComparison (f : X ⟶ Y) :
    ((extension X ⋙ (baseChange f).sheafPushforwardContinuous (Type u)
      (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X)) ⋙
      (smallEquivalence Y).inverse) ≅ directImage f :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (extension X)
      (Functor.sheafPushforwardContinuousComp (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion Y)
        (etaleBaseChange f) (Type u) (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology Y)
        (smallEtaleTopology Y) (spacesEtaleTopology X)).symm)
    (smallEquivalence Y).inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (extension X)
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft
            ((etaleBaseChange f).sheafPushforwardContinuous (Type u)
              (smallEtaleTopology Y) (spacesEtaleTopology X))
            (smallEquivalence Y).unitIso.symm ≪≫ Functor.rightUnitor _)

/-- Composing the concrete chart equivalences and Kan/sheafification adjunction
supplies the actual unit and counit. -/
def adjunction (f : X ⟶ Y) : inverseImage f ⊣ directImage f :=
  ((smallEquivalence Y).toAdjunction.comp
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (baseChange f) (Type u)
      (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology Y) (spacesEtaleTopology X)).comp
        (siteEquivalence X).toAdjunction)).ofNatIsoRight (rightComparison f)

end AlgebraicGeometry.AlgebraicSpace.EtaleTopos
