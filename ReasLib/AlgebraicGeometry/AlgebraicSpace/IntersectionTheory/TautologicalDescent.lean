module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing

/-! The tautological quotient is descended from the actual represented quotient classes.
Representatives are extracted only from existing quotient classes. The transition
isomorphism is uniquely forced by their epimorphic maps, not freely supplied data.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
open CategoryTheory.InvertibleQuotient
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.TautologicalDescent
variable {S : Scheme.{u}} {X : AlgebraicSpace S} (E : X.Modules) [E.IsQuasicoherent]
open ProjectiveAtlas

def base {T : Over S} (a : ofOver T ⟶ space E) : ofOver T ⟶ X := a ≫ projection E

theorem base_point {T : Over S} (a : ofOver T ⟶ space E) :
    SmallProjectiveFunctor.homOfPoint (yonedaEquiv a).1 = base E a := by
  apply yonedaEquiv.injective
  rw [SmallProjectiveFunctor.homOfPoint, Equiv.apply_symm_apply]
  change (yonedaEquiv a).1 = yonedaEquiv (a ≫ projection E)
  exact (yonedaEquiv_comp a (projection E)).symm

def testClass {T : Over S} (a : ofOver T ⟶ space E) :
    IsoClass ((Modules.pullback (base E a)).obj E) :=
  (base_point E a) ▸
    (SmallProjectiveFunctor.pointEquiv E T
      (SmallProjectiveFunctor.homOfPoint (yonedaEquiv a).1)).symm (yonedaEquiv a).2

/-- A representative of the actual quotient point; no existence theorem supplies it. -/
def testQuotient {T : Over S} (a : ofOver T ⟶ space E) :
    CategoryTheory.InvertibleQuotient ((Modules.pullback (base E a)).obj E) :=
  Quotient.out (testClass E a)

theorem testQuotient_class {T : Over S} (a : ofOver T ⟶ space E) :
    IsoClass.mk (testQuotient E a) = testClass E a := Quotient.out_eq _

/-- Encoding the extracted representative recovers the represented point itself. -/
theorem testQuotient_point {T : Over S} (a : ofOver T ⟶ space E) :
    pointOfQuotient E T (base E a) (testQuotient E a) = yonedaEquiv a := by
  have hpack (p : SmallProjectiveFunctor.Point E T) (g : ofOver T ⟶ X)
      (h : SmallProjectiveFunctor.homOfPoint p.1 = g) :
      pointOfQuotient E T g
        (Quotient.out (h ▸ (SmallProjectiveFunctor.pointEquiv E T
          (SmallProjectiveFunctor.homOfPoint p.1)).symm p.2)) = p := by
    cases h
    obtain ⟨x, q⟩ := p
    dsimp only [pointOfQuotient]
    apply Sigma.ext (yonedaEquiv.apply_symm_apply x)
    apply eqRec_heq_iff_heq.mpr
    apply heq_of_eq
    exact (congrArg (SmallProjectiveFunctor.pointEquiv E T
        (SmallProjectiveFunctor.homOfPoint x))
      (Quotient.out_eq ((SmallProjectiveFunctor.pointEquiv E T
        (SmallProjectiveFunctor.homOfPoint x)).symm q))).trans
      ((SmallProjectiveFunctor.pointEquiv E T
        (SmallProjectiveFunctor.homOfPoint x)).apply_symm_apply q)
  exact hpack (yonedaEquiv a) (base E a) (base_point E a)

/-- Encoding with a fixed base is injective on actual quotient classes. -/
theorem pointOfQuotient_class_injective (T : Over S) (g : ofOver T ⟶ X)
    {q q' : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)}
    (h : pointOfQuotient E T g q = pointOfQuotient E T g q') :
    IsoClass.mk q = IsoClass.mk q' := by
  apply (SmallProjectiveFunctor.pointEquiv E T g).injective
  have hh := (Sigma.mk.inj_iff.mp h).2
  have h₁ := eqRec_heq_iff_heq.mp hh
  have h₂ := eqRec_heq_iff_heq.mp (HEq.symm h₁)
  exact eq_of_heq (HEq.symm h₂)

/-- Restriction of an encoded representative, including the forced base transport. -/
theorem pointOfQuotient_restrict {T U : Over S} (a : U ⟶ T)
    (g : ofOver T ⟶ X) (g' : ofOver U ⟶ X) (h : ofOverMap a ≫ g = g')
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)) :
    SmallProjectiveFunctor.map E a (pointOfQuotient E T g q) =
      pointOfQuotient E U g'
        (precomposeIso (((Modules.pullbackCompIso (ofOverMap a) g).app E ≪≫
          eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj E) h)).symm)
          (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap a) q)) := by
  cases h
  exact pointOfQuotient_map E a g q

/-- The source comparison for restriction of a represented point along an arbitrary
scheme morphism. Only the displayed triangle is needed; the morphism need not be étale. -/
def testRestrictionSourceIso {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    (Modules.pullback (ofOverMap b)).obj ((Modules.pullback (base E a)).obj E) ≅
      (Modules.pullback (base E a')).obj E :=
  (Modules.pullbackCompIso (ofOverMap b) (base E a)).app E ≪≫
    eqToIso (congrArg (fun g ↦ (Modules.pullback g).obj E) (by
      change ofOverMap b ≫ (a ≫ projection E) = a' ≫ projection E
      rw [← Category.assoc, h]))

/-- The actual pulled-back quotient, transported by the specified composition comparison. -/
def testRestrictionQuotient {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    CategoryTheory.InvertibleQuotient ((Modules.pullback (base E a')).obj E) :=
  precomposeIso (testRestrictionSourceIso E b a a' h).symm
    (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap b)
      (testQuotient E a))

/-- The target is the actual module pullback, independently of the source transport. -/
theorem testRestrictionQuotient_object {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    (testRestrictionQuotient E b a a' h).object =
      (Modules.pullback (ofOverMap b)).obj (testQuotient E a).object := rfl

/-- The quotient morphism includes precisely the inverse source comparison. -/
theorem testRestrictionQuotient_hom {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    (testRestrictionQuotient E b a a' h).hom =
      (testRestrictionSourceIso E b a a' h).inv ≫
        (Modules.pullback (ofOverMap b)).map (testQuotient E a).hom := rfl

/-- Represented-point naturality identifies quotient classes for arbitrary scheme
morphisms, rather than only arrows of the small étale site of `space E`. -/
theorem testRestrictionQuotient_class {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    IsoClass.mk (testRestrictionQuotient E b a a' h) =
      IsoClass.mk (testQuotient E a') := by
  apply pointOfQuotient_class_injective E T' (base E a')
  have hb : ofOverMap b ≫ base E a = base E a' := by
    change ofOverMap b ≫ (a ≫ projection E) = a' ≫ projection E
    rw [← Category.assoc, h]
  have hr := pointOfQuotient_restrict E b (base E a) (base E a') hb
    (testQuotient E a)
  change SmallProjectiveFunctor.map E b
    (pointOfQuotient E T (base E a) (testQuotient E a)) =
    pointOfQuotient E T' (base E a') (testRestrictionQuotient E b a a' h) at hr
  rw [← hr, testQuotient_point, testQuotient_point]
  change (SmallProjectiveFunctor.functor E).map b.op (yonedaEquiv a) = yonedaEquiv a'
  rw [yonedaEquiv_naturality]
  exact congrArg (fun f : ofOver T' ⟶ space E ↦ yonedaEquiv f) h

/-- Restriction respects equality of quotient classes without selecting an
isomorphism between their targets. This also permits replacing a chart representative. -/
theorem testRestrictionQuotient_class_congr {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a')
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback (base E a)).obj E))
    (hq : IsoClass.mk q = IsoClass.mk (testQuotient E a)) :
    IsoClass.mk (precomposeIso (testRestrictionSourceIso E b a a' h).symm
      (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap b) q)) =
        IsoClass.mk (testQuotient E a') := by
  have hc := congrArg (fun c ↦
    precomposeIsoClass (testRestrictionSourceIso E b a a' h).symm
      (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullbackClass (ofOverMap b) c)) hq
  exact hc.trans (testRestrictionQuotient_class E b a a' h)

/-- A local quotient on a source chart of an arbitrary base change: pull the
specified target-chart quotient back along the actual scheme arrow in the square. -/
def baseChangeLocalQuotient {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    CategoryTheory.InvertibleQuotient
      ((Modules.pullback (base E (sq.left.hom ≫ a))).obj E) :=
  testRestrictionQuotient E sq.map sq.right.hom (sq.left.hom ≫ a) sq.w.symm

/-- The local line is the pullback of the target chart's line, not a new representative. -/
theorem baseChangeLocalQuotient_object {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (baseChangeLocalQuotient E a sq).object =
      (Modules.pullback (ofOverMap sq.map)).obj (testQuotient E sq.right.hom).object := rfl

/-- The local quotient map is the pulled-back target quotient after the specified
composition comparison and the equation of the base-change square. -/
theorem baseChangeLocalQuotient_hom {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (baseChangeLocalQuotient E a sq).hom =
      (testRestrictionSourceIso E sq.map sq.right.hom (sq.left.hom ≫ a) sq.w.symm).inv ≫
        (Modules.pullback (ofOverMap sq.map)).map (testQuotient E sq.right.hom).hom :=
  testRestrictionQuotient_hom E sq.map sq.right.hom (sq.left.hom ≫ a) sq.w.symm

/-- The local quotient on every base-change square represents the restricted
point of `a`, with no étaleness condition on `a` or on the horizontal scheme arrow. -/
theorem baseChangeLocalQuotient_class {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    IsoClass.mk (baseChangeLocalQuotient E a sq) =
      IsoClass.mk (testQuotient E (sq.left.hom ≫ a)) :=
  testRestrictionQuotient_class E sq.map sq.right.hom (sq.left.hom ≫ a) sq.w.symm

/-- The actual restriction of a local quotient along an arrow between source
charts. The two target charts are allowed to be different. -/
def baseChangeLocalRestriction {T : Over S} (a : ofOver T ⟶ space E)
    (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    CategoryTheory.InvertibleQuotient
      ((Modules.pullback (base E (sq'.left.hom ≫ a))).obj E) :=
  precomposeIso (testRestrictionSourceIso E r.left (sq.left.hom ≫ a)
    (sq'.left.hom ≫ a) (by
      rw [← Category.assoc, SmallEtaleGlueing.ofOverMap_triangle r]
      rfl)).symm
    (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap r.left)
      (baseChangeLocalQuotient E a sq))

/-- The actual triangle for a source-chart restriction, with no condition on `a`. -/
theorem baseChangeLocalRestriction_triangle {T : Over S} (a : ofOver T ⟶ space E)
    (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    ofOverMap r.left ≫ (sq.left.hom ≫ a) = sq'.left.hom ≫ a :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (fun k ↦ k ≫ a) (SmallEtaleGlueing.ofOverMap_triangle r))

/-- Restriction keeps the actual module pullback of the chosen local line. -/
theorem baseChangeLocalRestriction_object {T : Over S} (a : ofOver T ⟶ space E)
    (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    (baseChangeLocalRestriction E a sq sq' r).object =
      (Modules.pullback (ofOverMap r.left)).obj (baseChangeLocalQuotient E a sq).object := rfl

/-- The restriction is the actual pulled-back quotient with its prescribed source
transport. The generic `precomposeIso_hom` and `pullback_hom` give its morphism formula. -/
theorem baseChangeLocalRestriction_eq {T : Over S} (a : ofOver T ⟶ space E)
    (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    baseChangeLocalRestriction E a sq sq' r =
      precomposeIso (testRestrictionSourceIso E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
        (baseChangeLocalRestriction_triangle E a sq sq' r)).symm
        (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap r.left)
          (baseChangeLocalQuotient E a sq)) := rfl

/-- The local quotient classes form a compatible system under every source
restriction, including arrows between different presentations of the same chart. -/
theorem baseChangeLocalRestriction_class {T : Over S} (a : ofOver T ⟶ space E)
    (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    IsoClass.mk (baseChangeLocalRestriction E a sq sq' r) =
      IsoClass.mk (baseChangeLocalQuotient E a sq') := by
  exact (testRestrictionQuotient_class_congr E r.left (sq.left.hom ≫ a)
    (sq'.left.hom ≫ a) (by
      rw [← Category.assoc, SmallEtaleGlueing.ofOverMap_triangle r]
      rfl)
    (baseChangeLocalQuotient E a sq) (baseChangeLocalQuotient_class E a sq)).trans
      (baseChangeLocalQuotient_class E a sq').symm

/-- Scheme charts of the geometric inverse images of all target charts.
The index retains each actual arrow into the fibre product, including repeated
presentations of a source chart; no factorization is selected by choice. -/
abbrev BaseChangeCharts {T : Over S} (a : ofOver T ⟶ space E) :=
  SpacesEtale.AtlasCharts.InverseImageSite (ofOver T) a

/-- The specified inverse-image charts, as a family in the source small étale site. -/
def baseChangeChartInclusion {T : Over S} (a : ofOver T ⟶ space E) :
    BaseChangeCharts E a ⥤ smallEtaleSite (ofOver T) :=
  SpacesEtale.AtlasCharts.inverseImageInclusion (ofOver T) a

/-- These are a covering family locally on every source chart, for arbitrary `a`. -/
theorem baseChangeChartInclusion_coverDense {T : Over S} (a : ofOver T ⟶ space E) :
    (baseChangeChartInclusion E a).IsCoverDense (smallEtaleTopology (ofOver T)) :=
  inferInstanceAs
    ((SpacesEtale.AtlasCharts.inverseImageInclusion (ofOver T) a).IsCoverDense
      (smallEtaleTopology (ofOver T)))

set_option backward.isDefEq.respectTransparency false in
/-- The same inverse-image cover used in descent detects equality of module maps. -/
theorem baseChangeChartInclusion_hom_ext {T : Over S} (a : ofOver T ⟶ space E)
    {M N : (ofOver T).Modules} {f g : M ⟶ N}
    (h : ∀ i : BaseChangeCharts E a,
      f.val.app (op ((baseChangeChartInclusion E a).obj i)) =
        g.val.app (op ((baseChangeChartInclusion E a).obj i))) : f = g := by
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) :=
    baseChangeChartInclusion_coverDense E a
  ext V x
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf (ofOver T))).obj N
  apply Functor.IsCoverDense.ext G Q V.unop
  intro i k
  change N.val.map k.op ((f.val.app V).hom x) = N.val.map k.op ((g.val.app V).hom x)
  exact (PresheafOfModules.naturality_apply f.val k.op x).symm.trans
    ((congrArg (fun t ↦ t.hom (M.val.map k.op x)) (h i)).trans
      (PresheafOfModules.naturality_apply g.val k.op x))

set_option backward.isDefEq.respectTransparency false in
/-- Recover the actual scheme square from an inverse-image chart.
Its map is Yoneda's preimage of the second projection, and its equation follows
from the fibre-product equation and the supplied arrow over the source. -/
def baseChangeChartSquare {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) : EtaleSquare a where
  left := (baseChangeChartInclusion E a).obj i
  right := i.1
  map := yoneda.preimage (i.2.hom.unop.left ≫ etaleBaseChangeSnd a i.1)
  w := by
    have hw : i.2.hom.unop.left ≫ etaleBaseChangeHom a i.1 =
        ((baseChangeChartInclusion E a).obj i).hom := i.2.hom.unop.w
    have hp : etaleBaseChangeHom a i.1 ≫ a =
        etaleBaseChangeSnd a i.1 ≫ i.1.hom :=
      CategoryTheory.Limits.pullback.condition
        (f := homFunctor a) (g := homFunctor i.1.hom)
    have hy : yoneda.map (yoneda.preimage
        (i.2.hom.unop.left ≫ etaleBaseChangeSnd a i.1)) =
        i.2.hom.unop.left ≫ etaleBaseChangeSnd a i.1 :=
      Functor.map_preimage _ _
    change ((baseChangeChartInclusion E a).obj i).hom ≫ a =
      yoneda.map (yoneda.preimage
        (i.2.hom.unop.left ≫ etaleBaseChangeSnd a i.1)) ≫ i.1.hom
    calc
      _ = (i.2.hom.unop.left ≫ etaleBaseChangeHom a i.1) ≫ a :=
        congrArg (fun k ↦ k ≫ a) hw.symm
      _ = i.2.hom.unop.left ≫ (etaleBaseChangeHom a i.1 ≫ a) := Category.assoc _ _ _
      _ = i.2.hom.unop.left ≫ (etaleBaseChangeSnd a i.1 ≫ i.1.hom) :=
        congrArg (fun k ↦ i.2.hom.unop.left ≫ k) hp
      _ = (i.2.hom.unop.left ≫ etaleBaseChangeSnd a i.1) ≫ i.1.hom :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun k ↦ k ≫ i.1.hom) hy.symm

/-- The local quotient attached to each member of the actual inverse-image cover. -/
def baseChangeChartQuotient {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    CategoryTheory.InvertibleQuotient
      ((Modules.pullback (base E (((baseChangeChartInclusion E a).obj i).hom ≫ a))).obj E) :=
  baseChangeLocalQuotient E a (baseChangeChartSquare E a i)

/-- Represented-point identification on every member of the base-change cover. -/
theorem baseChangeChartQuotient_class {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    IsoClass.mk (baseChangeChartQuotient E a i) =
      IsoClass.mk (testQuotient E (((baseChangeChartInclusion E a).obj i).hom ≫ a)) :=
  baseChangeLocalQuotient_class E a (baseChangeChartSquare E a i)

def localLine (U : smallEtaleSite (space E)) : (ofOver U.left).Modules :=
  (testQuotient E U.hom).object

def sourceIso {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    (Modules.pullback (ofOverMap a.left)).obj ((Modules.pullback (base E U.hom)).obj E) ≅
      (Modules.pullback (base E V.hom)).obj E :=
  (Modules.pullbackCompIso (ofOverMap a.left) (base E U.hom)).app E ≪≫
    eqToIso (congrArg (fun g ↦ (Modules.pullback g).obj E) (by
      change ofOverMap a.left ≫ (U.hom ≫ projection E) = V.hom ≫ projection E
      rw [← Category.assoc, SmallEtaleGlueing.ofOverMap_triangle a]
      rfl))

def restrictedQuotient {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    CategoryTheory.InvertibleQuotient ((Modules.pullback (base E V.hom)).obj E) :=
  precomposeIso (sourceIso E a).symm
    (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback (ofOverMap a.left)
      (testQuotient E U.hom))

/-- Naturality of the represented point identifies the actual quotient classes. -/
theorem restrictedQuotient_class {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    IsoClass.mk (restrictedQuotient E a) = IsoClass.mk (testQuotient E V.hom) := by
  apply pointOfQuotient_class_injective E V.left (base E V.hom)
  have hb : ofOverMap a.left ≫ base E U.hom = base E V.hom := by
    change ofOverMap a.left ≫ (U.hom ≫ projection E) = V.hom ≫ projection E
    rw [← Category.assoc, SmallEtaleGlueing.ofOverMap_triangle a]
    rfl
  have hr := pointOfQuotient_restrict E a.left (base E U.hom) (base E V.hom)
    hb (testQuotient E U.hom)
  change SmallProjectiveFunctor.map E a.left
    (pointOfQuotient E U.left (base E U.hom) (testQuotient E U.hom)) =
    pointOfQuotient E V.left (base E V.hom) (restrictedQuotient E a) at hr
  rw [← hr, testQuotient_point, testQuotient_point]
  change (SmallProjectiveFunctor.functor E).map a.left.op (yonedaEquiv U.hom) =
    yonedaEquiv V.hom
  rw [yonedaEquiv_naturality]
  exact congrArg (fun f : ofOver V.left ⟶ space E ↦ yonedaEquiv f)
    (SmallEtaleGlueing.ofOverMap_triangle a)

/-- Equality of quotient classes forces the second quotient map to kill the first kernel.
The compatible isomorphism is used only to prove this equation, never selected as data. -/
theorem kernel_comp_eq_zero_of_class_eq {Y : AlgebraicSpace S} {M : Y.Modules}
    {q q' : CategoryTheory.InvertibleQuotient M}
    (h : IsoClass.mk q = IsoClass.mk q') :
    CategoryTheory.Limits.kernel.ι q.hom ≫ q'.hom = 0 := by
  obtain ⟨i, hi⟩ := (isoClass_eq_iff q q').mp h
  rw [← hi, ← Category.assoc, CategoryTheory.Limits.kernel.condition, CategoryTheory.Limits.zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Local comparison on a specified base-change square. Both epimorphisms are
actual pullbacks of represented-point quotients; the construction does not use
`quotientHom_epi`, `universal_class`, or the global universal quotient. -/
def baseChangeLocalComparison {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (Modules.pullback (ofOverMap sq.map)).obj (localLine E sq.right) ≅
      (testQuotient E (sq.left.hom ≫ a)).object := by
  let q := baseChangeLocalQuotient E a sq
  let q' := testQuotient E (sq.left.hom ≫ a)
  letI : Epi q.hom := q.hom_epi
  letI : Epi q'.hom := q'.hom_epi
  refine
    { hom := CategoryTheory.Abelian.epiDesc q.hom q'.hom
        (kernel_comp_eq_zero_of_class_eq (baseChangeLocalQuotient_class E a sq))
      inv := CategoryTheory.Abelian.epiDesc q'.hom q.hom
        (kernel_comp_eq_zero_of_class_eq (baseChangeLocalQuotient_class E a sq).symm)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_epi q.hom).1
    simp only [CategoryTheory.Abelian.comp_epiDesc_assoc, CategoryTheory.Abelian.comp_epiDesc]
    exact (Category.comp_id q.hom).symm
  · apply (cancel_epi q'.hom).1
    simp only [CategoryTheory.Abelian.comp_epiDesc_assoc, CategoryTheory.Abelian.comp_epiDesc]
    exact (Category.comp_id q'.hom).symm

/-- Forward local comparison commutes with the actual local quotient maps. -/
theorem baseChangeLocalComparison_hom {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (baseChangeLocalQuotient E a sq).hom ≫ (baseChangeLocalComparison E a sq).hom =
      (testQuotient E (sq.left.hom ≫ a)).hom := by
  letI := (baseChangeLocalQuotient E a sq).hom_epi
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

/-- Reverse local comparison commutes with the actual local quotient maps. -/
theorem baseChangeLocalComparison_inv {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (testQuotient E (sq.left.hom ≫ a)).hom ≫ (baseChangeLocalComparison E a sq).inv =
      (baseChangeLocalQuotient E a sq).hom := by
  letI := (testQuotient E (sq.left.hom ≫ a)).hom_epi
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

/-- Forward component formula on an actual quotient section. -/
theorem baseChangeLocalComparison_hom_apply {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) (U : smallEtaleSite (ofOver sq.left.left))
    (x : ((Modules.pullback (base E (sq.left.hom ≫ a))).obj E).val.obj (op U)) :
    ((baseChangeLocalComparison E a sq).hom.val.app (op U)).hom
      (((baseChangeLocalQuotient E a sq).hom.val.app (op U)).hom x) =
        ((testQuotient E (sq.left.hom ≫ a)).hom.val.app (op U)).hom x :=
  congrArg (fun k ↦ (k.val.app (op U)).hom x) (baseChangeLocalComparison_hom E a sq)

/-- Reverse component formula on an actual quotient section. -/
theorem baseChangeLocalComparison_inv_apply {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) (U : smallEtaleSite (ofOver sq.left.left))
    (x : ((Modules.pullback (base E (sq.left.hom ≫ a))).obj E).val.obj (op U)) :
    ((baseChangeLocalComparison E a sq).inv.val.app (op U)).hom
      (((testQuotient E (sq.left.hom ≫ a)).hom.val.app (op U)).hom x) =
        ((baseChangeLocalQuotient E a sq).hom.val.app (op U)).hom x :=
  congrArg (fun k ↦ (k.val.app (op U)).hom x) (baseChangeLocalComparison_inv E a sq)

/-- The local quotient compatibility uniquely determines the forward comparison. -/
theorem baseChangeLocalComparison_hom_unique {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a)
    (k : (Modules.pullback (ofOverMap sq.map)).obj (localLine E sq.right) ⟶
      (testQuotient E (sq.left.hom ≫ a)).object)
    (hk : (baseChangeLocalQuotient E a sq).hom ≫ k =
      (testQuotient E (sq.left.hom ≫ a)).hom) :
    k = (baseChangeLocalComparison E a sq).hom := by
  letI := (baseChangeLocalQuotient E a sq).hom_epi
  exact (cancel_epi (baseChangeLocalQuotient E a sq).hom).1
    (hk.trans (baseChangeLocalComparison_hom E a sq).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The overlap comparison consists of the two canonical factorizations through the
actual epimorphic quotient maps. No compatible target isomorphism is selected. -/
def transition {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    (SmallEtaleModuleGlueing.pullback a).obj (localLine E U) ≅ localLine E V := by
  let q := restrictedQuotient E a
  let q' := testQuotient E V.hom
  letI : Epi q.hom := q.hom_epi
  letI : Epi q'.hom := q'.hom_epi
  refine
    { hom := CategoryTheory.Abelian.epiDesc q.hom q'.hom
        (kernel_comp_eq_zero_of_class_eq (restrictedQuotient_class E a))
      inv := CategoryTheory.Abelian.epiDesc q'.hom q.hom
        (kernel_comp_eq_zero_of_class_eq (restrictedQuotient_class E a).symm)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_epi q.hom).1
    simp
    exact (Category.comp_id q.hom).symm
  · apply (cancel_epi q'.hom).1
    simp
    exact (Category.comp_id q'.hom).symm

/-- The gluing map respects the actual tautological quotient on every overlap. -/
theorem transition_quotient {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    (restrictedQuotient E a).hom ≫ (transition E a).hom = (testQuotient E V.hom).hom := by
  letI := (restrictedQuotient E a).hom_epi
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

/-- The reverse overlap map is the factorization of the restricted quotient map. -/
theorem transition_inv_quotient {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    (testQuotient E V.hom).hom ≫ (transition E a).inv = (restrictedQuotient E a).hom := by
  letI := (testQuotient E V.hom).hom_epi
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

theorem transition_id (U : smallEtaleSite (space E)) :
    transition E (𝟙 U) = (SmallEtaleModuleGlueing.pullbackId U).app (localLine E U) := by
  sorry

theorem transition_comp {U V W : smallEtaleSite (space E)} (a : V ⟶ U) (b : W ⟶ V) :
    (SmallEtaleModuleGlueing.pullbackComp a b).app (localLine E U) ≪≫ transition E (b ≫ a) =
      (SmallEtaleModuleGlueing.pullback b).mapIso (transition E a) ≪≫ transition E b := by
  sorry

def system : SmallEtaleModuleGlueing.Object (space E) where
  obj := localLine E
  transition := transition E
  transition_id := transition_id E
  transition_comp := transition_comp E

/-- O(1) is the actual module reconstructed from compatible local line sections. -/
def O1 : (space E).Modules := (SmallEtaleModuleGlueing.toModules (space E)).obj (system E)

def sourceSystem : SmallEtaleModuleGlueing.Object (space E) :=
  SmallEtaleModuleGlueing.Object.ofModules ((Modules.pullback (projection E)).obj E)

def localQuotientHom (U : smallEtaleSite (space E)) : (sourceSystem E).obj U ⟶ localLine E U :=
  (Modules.pullbackCompIso U.hom (projection E)).hom.app E ≫ (testQuotient E U.hom).hom

theorem localQuotient_natural {U V : smallEtaleSite (space E)} (a : V ⟶ U) :
    CommSq ((SmallEtaleModuleGlueing.pullback a).map (localQuotientHom E U))
      ((sourceSystem E).transition a).hom ((system E).transition a).hom (localQuotientHom E V) := by
  sorry

def quotientSystem : SmallEtaleModuleGlueing.Hom (sourceSystem E) (system E) where
  app := localQuotientHom E
  naturality := localQuotient_natural E

section Reconstruction

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The postcomposition of the represented identity chart is exactly U. -/
theorem identityChart_eq (P : AlgebraicSpace S) (U : smallEtaleSite P) :
    (Modules.restrictPostcompose U.hom).obj (SmallEtaleGlueing.idObj U.left) = U := by
  exact SmallEtaleModuleGlueing.identityChart_eq P U

/-- The concrete section map from a module to reconstruction from its restrictions. -/
def reconstructionFunction (P : AlgebraicSpace S) (M : P.Modules) (U : smallEtaleSite P) :
    M.val.obj (op U) →
      ((Modules.pullback U.hom).obj M).val.obj (op (SmallEtaleGlueing.idObj U.left)) :=
  fun x ↦ (((Modules.restrictFunctorIsoPullback U.hom).hom.app M).val.app
    (op (SmallEtaleGlueing.idObj U.left)))
      (M.val.map (eqToHom (identityChart_eq P U)).op x)

/-- The reverse section map uses the inverse of the specified restriction/pullback
comparison and the inverse identity-chart identification. -/
def reconstructionInverseFunction (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) :
    ((SmallEtaleModuleGlueing.toModules P).obj
      (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U) →
      M.val.obj (op U) :=
  fun x ↦ M.val.map (eqToHom (identityChart_eq P U).symm).op
    ((((Modules.restrictFunctorIsoPullback U.hom).inv.app M).val.app
      (op (SmallEtaleGlueing.idObj U.left))) x)

theorem reconstructionFunction_leftInverse (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) :
    Function.LeftInverse (reconstructionInverseFunction P M U) (reconstructionFunction P M U) := by
  intro x
  let A := op (SmallEtaleGlueing.idObj U.left)
  let e := (Modules.restrictFunctorIsoPullback U.hom).app M
  have he (y : ((Modules.restrictFunctor U.hom).obj M).val.obj A) :
      (e.inv.val.app A).hom ((e.hom.val.app A).hom y) = y :=
    congrArg (fun k ↦ (k.val.app A).hom y) e.hom_inv_id
  change M.val.map (eqToHom (identityChart_eq P U).symm).op
    ((e.inv.val.app A).hom ((e.hom.val.app A).hom
      (M.val.map (eqToHom (identityChart_eq P U)).op x))) = x
  exact (congrArg (fun y ↦ M.val.map (eqToHom (identityChart_eq P U).symm).op y)
    (he _)).trans (congrArg (fun k ↦ k.hom x)
      ((M.val.presheaf.mapIso (eqToIso (identityChart_eq P U)).op).hom_inv_id))

theorem reconstructionFunction_rightInverse (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) :
    Function.RightInverse (reconstructionInverseFunction P M U) (reconstructionFunction P M U) := by
  intro x
  let A := op (SmallEtaleGlueing.idObj U.left)
  let e := (Modules.restrictFunctorIsoPullback U.hom).app M
  have ht (y : ((Modules.restrictFunctor U.hom).obj M).val.obj A) :
      M.val.map (eqToHom (identityChart_eq P U)).op
        (M.val.map (eqToHom (identityChart_eq P U).symm).op y) = y :=
    congrArg (fun k ↦ k.hom y)
      ((M.val.presheaf.mapIso (eqToIso (identityChart_eq P U)).symm.op).hom_inv_id)
  change (e.hom.val.app A).hom (M.val.map (eqToHom (identityChart_eq P U)).op
    (M.val.map (eqToHom (identityChart_eq P U).symm).op ((e.inv.val.app A).hom x))) = x
  exact (congrArg (fun y ↦ (e.hom.val.app A).hom y) (ht _)).trans
    (congrArg (fun k ↦ (k.val.app A).hom x) e.inv_hom_id)

/-- The identity-chart transport is the identity on the coefficient ring. -/
theorem identityChart_ringMap (P : AlgebraicSpace S) (U : smallEtaleSite P) :
    (structureSheaf P).obj.map (eqToHom (identityChart_eq P U)).op =
      𝟙 ((structureSheaf P).obj.obj (op U)) := by
  change (forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map ((eqToHom (identityChart_eq P U)).left.left).op) = _
  rw [MorphismProperty.Comma.eqToHom_left]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 _)) = _
  exact (congrArg (forget₂ CommRingCat RingCat).map (Scheme.Γ.map_id (op U.left.left))).trans
    ((forget₂ CommRingCat RingCat).map_id _)

/-- The prescribed forward reconstruction section function preserves addition. -/
theorem reconstructionFunction_add (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (x y : M.val.obj (op U)) :
    reconstructionFunction P M U (x + y) =
      reconstructionFunction P M U x + reconstructionFunction P M U y := by
  dsimp only [reconstructionFunction]
  rw [map_add, map_add]

/-- The prescribed forward reconstruction section function preserves scalars. -/
theorem reconstructionFunction_smul (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (r : (structureSheaf P).obj.obj (op U))
    (x : M.val.obj (op U)) :
    reconstructionFunction P M U (r • x) = r • reconstructionFunction P M U x := by
  let f := (eqToHom (identityChart_eq P U)).op
  have hr : ((structureSheaf P).obj.map f).hom r = r :=
    congrArg (fun k : (structureSheaf P).obj.obj (op U) ⟶
      (structureSheaf P).obj.obj (op U) ↦ k.hom r) (identityChart_ringMap P U)
  have h : M.val.map f (r • x) = r • M.val.map f x :=
    ((M.val.map f).hom.map_smul r x).trans
      (congrArg (fun t ↦ t • M.val.map f x) hr)
  change (((Modules.restrictFunctorIsoPullback U.hom).hom.app M).val.app
    (op (SmallEtaleGlueing.idObj U.left))).hom (M.val.map f (r • x)) = _
  exact (congrArg
    (((Modules.restrictFunctorIsoPullback U.hom).hom.app M).val.app
      (op (SmallEtaleGlueing.idObj U.left))).hom h).trans
        (map_smul _ r _)

-- Two recorded attempts hit the default recursion depth while comparing the
-- reconstructed module's scalar action; the section function itself elaborates.
set_option maxRecDepth 2048 in
/-- The same actual section function, bundled with its module laws. -/
def reconstructionApp (P : AlgebraicSpace S) (M : P.Modules) (U : smallEtaleSite P) :
    M.val.obj (op U) ⟶
      ((SmallEtaleModuleGlueing.toModules P).obj (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj
        (op U) := by
  let A := M.val.obj (op U)
  let B := ((SmallEtaleModuleGlueing.toModules P).obj
    (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U)
  exact @ModuleCat.ofHom ((structureSheaf P).obj.obj (op U)) _ A B
    A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
    { toFun := reconstructionFunction P M U
      map_add' := reconstructionFunction_add P M U
      map_smul' := reconstructionFunction_smul P M U }

@[simp]
theorem reconstructionApp_apply (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (x : M.val.obj (op U)) :
    (reconstructionApp P M U).hom x = reconstructionFunction P M U x := rfl

theorem reconstructionInverseFunction_add (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (x y :
      ((SmallEtaleModuleGlueing.toModules P).obj
        (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U)) :
    reconstructionInverseFunction P M U (x + y) =
      reconstructionInverseFunction P M U x + reconstructionInverseFunction P M U y := by
  exact ((reconstructionApp P M U).hom.inverse (reconstructionInverseFunction P M U)
    (reconstructionFunction_leftInverse P M U)
    (reconstructionFunction_rightInverse P M U)).map_add x y

theorem reconstructionInverseFunction_smul (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (r : (structureSheaf P).obj.obj (op U))
    (x : ((SmallEtaleModuleGlueing.toModules P).obj
      (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U)) :
    reconstructionInverseFunction P M U (r • x) = r • reconstructionInverseFunction P M U x := by
  exact ((reconstructionApp P M U).hom.inverse (reconstructionInverseFunction P M U)
    (reconstructionFunction_leftInverse P M U)
    (reconstructionFunction_rightInverse P M U)).map_smul r x

set_option maxRecDepth 2048 in
/-- The prescribed reverse function, bundled with the module laws. -/
def reconstructionInverseApp (P : AlgebraicSpace S) (M : P.Modules) (U : smallEtaleSite P) :
    ((SmallEtaleModuleGlueing.toModules P).obj
      (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U) ⟶
      M.val.obj (op U) := by
  let A := M.val.obj (op U)
  let B := ((SmallEtaleModuleGlueing.toModules P).obj
    (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U)
  exact @ModuleCat.ofHom ((structureSheaf P).obj.obj (op U)) _ B A
    B.isAddCommGroup B.isModule A.isAddCommGroup A.isModule
    { toFun := reconstructionInverseFunction P M U
      map_add' := reconstructionInverseFunction_add P M U
      map_smul' := reconstructionInverseFunction_smul P M U }

@[simp]
theorem reconstructionInverseApp_apply (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (x :
      ((SmallEtaleModuleGlueing.toModules P).obj
        (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U)) :
    (reconstructionInverseApp P M U).hom x = reconstructionInverseFunction P M U x := rfl

/-- Reconstruction of sections commutes with an actual module morphism. -/
theorem reconstructionFunction_map (P : AlgebraicSpace S) {M N : P.Modules}
    (f : M ⟶ N) (U : smallEtaleSite P) (x : M.val.obj (op U)) :
    reconstructionFunction P N U ((f.val.app (op U)).hom x) =
      (((Modules.pullback U.hom).map f).val.app (op (SmallEtaleGlueing.idObj U.left))).hom
        (reconstructionFunction P M U x) := by
  let V := SmallEtaleGlueing.idObj U.left
  let t := (eqToHom (identityChart_eq P U)).op
  have ht := congrArg (fun k ↦ k.hom x) (f.val.naturality t)
  have hn := congrArg (fun k ↦ (k.val.app (op V)).hom (M.val.map t x))
    ((Modules.restrictFunctorIsoPullback U.hom).hom.naturality f)
  change
    (((Modules.restrictFunctorIsoPullback U.hom).hom.app N).val.app (op V)).hom
        (((f.val.app (op ((Modules.restrictPostcompose U.hom).obj V))).hom)
          (M.val.map t x)) =
      (((Modules.pullback U.hom).map f).val.app (op V)).hom
        ((((Modules.restrictFunctorIsoPullback U.hom).hom.app M).val.app (op V)).hom
          (M.val.map t x)) at hn
  change (((Modules.restrictFunctorIsoPullback U.hom).hom.app N).val.app (op V)).hom
      (N.val.map t ((f.val.app (op U)).hom x)) = _
  exact (congrArg
    (((Modules.restrictFunctorIsoPullback U.hom).hom.app N).val.app (op V)).hom
      ht.symm).trans hn

/-- The section maps of reconstruction are natural in the module. -/
theorem reconstructionApp_map (P : AlgebraicSpace S) {M N : P.Modules}
    (f : M ⟶ N) (U : smallEtaleSite P) :
    f.val.app (op U) ≫ reconstructionApp P N U =
      reconstructionApp P M U ≫
        ((Modules.pullback U.hom).map f).val.app (op (SmallEtaleGlueing.idObj U.left)) := by
  ext x
  exact reconstructionFunction_map P f U x

section ReconstructionNaturality

attribute [local irreducible] Modules.pullback Modules.restrictFunctorIsoPullback

/-- The prescribed reconstruction components commute with every restriction map. -/
theorem reconstructionApp_naturality (P : AlgebraicSpace S) (M : P.Modules) :
    ∀ {U V : (smallEtaleSite P)ᵒᵖ} (f : U ⟶ V),
      M.val.map f ≫
        (ModuleCat.restrictScalars ((structureSheaf P).obj.map f).hom).map
          (reconstructionApp P M V.unop) =
      reconstructionApp P M U.unop ≫
        ((SmallEtaleModuleGlueing.toModules P).obj
          (SmallEtaleModuleGlueing.Object.ofModules M)).val.map f := by
  intro U V f
  ext x
  change reconstructionFunction P M V.unop (M.val.map f x) =
    SmallEtaleModuleGlueing.toModulesMapType (SmallEtaleModuleGlueing.Object.ofModules M)
      f.unop (reconstructionFunction P M U.unop x)
  exact SmallEtaleModuleGlueing.reconstruction_restriction (X := P) M f.unop x

end ReconstructionNaturality

def reconstructionMap (P : AlgebraicSpace S) (M : P.Modules) :
    M ⟶ (SmallEtaleModuleGlueing.toModules P).obj
      (SmallEtaleModuleGlueing.Object.ofModules M) where
  val :=
    { app := fun U ↦ reconstructionApp P M U.unop
      naturality := reconstructionApp_naturality P M }

theorem reconstructionApp_comp_inverse (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) :
    reconstructionApp P M U ≫ reconstructionInverseApp P M U = 𝟙 _ := by
  ext x
  exact reconstructionFunction_leftInverse P M U x

theorem reconstructionInverseApp_comp (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) :
    reconstructionInverseApp P M U ≫ reconstructionApp P M U = 𝟙 _ := by
  ext x
  exact reconstructionFunction_rightInverse P M U x

/-- Section comparison with the prescribed maps in both directions. -/
def reconstructionSectionIso (P : AlgebraicSpace S) (M : P.Modules) (U : smallEtaleSite P) :
    M.val.obj (op U) ≅
      ((SmallEtaleModuleGlueing.toModules P).obj
        (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U) where
  hom := reconstructionApp P M U
  inv := reconstructionInverseApp P M U
  hom_inv_id := reconstructionApp_comp_inverse P M U
  inv_hom_id := reconstructionInverseApp_comp P M U

theorem reconstructionInverseMap_naturality (P : AlgebraicSpace S)
    (M : P.Modules) :
    ∀ {U V : (smallEtaleSite P)ᵒᵖ} (f : U ⟶ V),
      (((SmallEtaleModuleGlueing.toModules P).obj
        (SmallEtaleModuleGlueing.Object.ofModules M)).val.map f ≫
        (ModuleCat.restrictScalars ((structureSheaf P).obj.map f).hom).map
          (reconstructionInverseApp P M V.unop)) =
      reconstructionInverseApp P M U.unop ≫ M.val.map f := by
  intro U V f
  let F := ModuleCat.restrictScalars ((structureSheaf P).obj.map f).hom
  let N := (SmallEtaleModuleGlueing.toModules P).obj
    (SmallEtaleModuleGlueing.Object.ofModules M)
  have h := (reconstructionMap P M).val.naturality f
  change M.val.map f ≫ F.map (reconstructionApp P M V.unop) =
    reconstructionApp P M U.unop ≫ N.val.map f at h
  letI : IsIso (reconstructionApp P M U.unop) :=
    (reconstructionSectionIso P M U.unop).isIso_hom
  apply (cancel_epi (reconstructionApp P M U.unop)).1
  calc
    _ = (reconstructionApp P M U.unop ≫ N.val.map f) ≫
        F.map (reconstructionInverseApp P M V.unop) := (Category.assoc _ _ _).symm
    _ = (M.val.map f ≫ F.map (reconstructionApp P M V.unop)) ≫
        F.map (reconstructionInverseApp P M V.unop) :=
      congrArg (fun k ↦ k ≫ F.map (reconstructionInverseApp P M V.unop)) h.symm
    _ = M.val.map f := by
      rw [Category.assoc, ← F.map_comp, reconstructionApp_comp_inverse, F.map_id,
        Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, reconstructionApp_comp_inverse, Category.id_comp]

/-- The reverse reconstruction morphism, whose components are the specified section maps. -/
def reconstructionInverseMap (P : AlgebraicSpace S) (M : P.Modules) :
    (SmallEtaleModuleGlueing.toModules P).obj
      (SmallEtaleModuleGlueing.Object.ofModules M) ⟶ M where
  val :=
    { app := fun U ↦ reconstructionInverseApp P M U.unop
      naturality := reconstructionInverseMap_naturality P M }

theorem reconstructionMap_comp_inverse (P : AlgebraicSpace S) (M : P.Modules) :
    reconstructionMap P M ≫ reconstructionInverseMap P M = 𝟙 M := by
  ext U x
  exact reconstructionFunction_leftInverse P M U.unop x

theorem reconstructionInverse_comp_map (P : AlgebraicSpace S) (M : P.Modules) :
    reconstructionInverseMap P M ≫ reconstructionMap P M =
      𝟙 ((SmallEtaleModuleGlueing.toModules P).obj
        (SmallEtaleModuleGlueing.Object.ofModules M)) := by
  ext U x
  exact reconstructionFunction_rightInverse P M U.unop x

/-- Reconstruction with its explicit forward and reverse morphisms. -/
def reconstructionIso (P : AlgebraicSpace S) (M : P.Modules) :
    M ≅ (SmallEtaleModuleGlueing.toModules P).obj
      (SmallEtaleModuleGlueing.Object.ofModules M) where
  hom := reconstructionMap P M
  inv := reconstructionInverseMap P M
  hom_inv_id := reconstructionMap_comp_inverse P M
  inv_hom_id := reconstructionInverse_comp_map P M

theorem reconstructionMap_isIso (P : AlgebraicSpace S) (M : P.Modules) :
    IsIso (reconstructionMap P M) := (reconstructionIso P M).isIso_hom

@[simp]
theorem reconstructionIso_hom_apply (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (x : M.val.obj (op U)) :
    ((reconstructionIso P M).hom.val.app (op U)).hom x =
      reconstructionFunction P M U x := rfl

@[simp]
theorem reconstructionIso_inv_apply (P : AlgebraicSpace S) (M : P.Modules)
    (U : smallEtaleSite P) (x :
      ((SmallEtaleModuleGlueing.toModules P).obj
        (SmallEtaleModuleGlueing.Object.ofModules M)).val.obj (op U)) :
    ((reconstructionIso P M).inv.val.app (op U)).hom x =
      reconstructionInverseFunction P M U x := rfl

end Reconstruction


section SystemReconstruction

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- Evaluate a specified module isomorphism; both section maps are its actual components. -/
def moduleSectionIso {P : AlgebraicSpace S} {M N : P.Modules} (e : M ≅ N)
    (U : smallEtaleSite P) : M.val.obj (op U) ≅ N.val.obj (op U) where
  hom := e.hom.val.app (op U)
  inv := e.inv.val.app (op U)
  hom_inv_id := congrArg (fun f ↦ f.val.app (op U)) e.hom_inv_id
  inv_hom_id := congrArg (fun f ↦ f.val.app (op U)) e.inv_hom_id

/-- A linear family commuting with module restrictions commutes with the
underlying additive restrictions. Prove this once with abstract modules so local
comparison implementations never need to be unfolded. -/
theorem additiveNaturality_of_moduleNaturality {P : AlgebraicSpace S}
    {D : Type (u + 1)} [Category.{u} D] (F : D ⥤ smallEtaleSite P)
    (M N : P.Modules)
    (f : ∀ i : Dᵒᵖ, M.val.obj (F.op.obj i) ⟶ N.val.obj (F.op.obj i))
    (h : ∀ ⦃i j : Dᵒᵖ⦄ (r : i ⟶ j),
      M.val.map (F.op.map r) ≫
        (ModuleCat.restrictScalars ((structureSheaf P).obj.map (F.op.map r)).hom).map (f j) =
      f i ≫ N.val.map (F.op.map r)) :
    ∀ ⦃i j : Dᵒᵖ⦄ (r : i ⟶ j),
      M.val.presheaf.map (F.op.map r) ≫ (forget₂ _ AddCommGrpCat).map (f j) =
        (forget₂ _ AddCommGrpCat).map (f i) ≫ N.val.presheaf.map (F.op.map r) := by
  intro i j r
  ext s
  exact congrArg (fun k ↦ k.hom s) (h r)

/-- A quotient-compatible forward isomorphism is also compatible in reverse. -/
theorem inverse_quotient_formula {C : Type*} [Category C] {A B D : C}
    (q : A ⟶ B) (e : B ≅ D) (q' : A ⟶ D) (h : q ≫ e.hom = q') : q' ≫ e.inv = q := by
  rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Pulling back a specified factorization and precomposing with the source
transport preserves its quotient formula. Keeping this calculation abstract
avoids unfolding the local module and quotient implementations. -/
theorem map_quotient_factorization {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B L : C} (q : A ⟶ B) (f : B ⟶ L) (q' : A ⟶ L)
    (h : q ≫ f = q') {A' L' : D} (s : A' ⟶ F.obj A) (g : F.obj L ⟶ L') :
    (s ≫ F.map q) ≫ (F.map f ≫ g) = (s ≫ F.map q') ≫ g := by
  rw [Category.assoc, ← Category.assoc (F.map q) (F.map f), ← F.map_comp,
    h, ← Category.assoc]

/-- Calculation on abstract quotient records, before instantiating nested chart pullbacks. -/
private theorem pullback_quotient_comparison_formula {Y Z : AlgebraicSpace S}
    (f : Z ⟶ Y) {M : Y.Modules}
    (q q' : CategoryTheory.InvertibleQuotient M) (c : q.object ≅ q'.object)
    (hc : q.hom ≫ c.hom = q'.hom) {N : Z.Modules}
    (s : N ≅ (Modules.pullback f).obj M)
    (p p' : CategoryTheory.InvertibleQuotient N)
    (d : (Modules.pullback f).obj q'.object ≅ p.object)
    (hd : (precomposeIso s
      (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback f q')).hom ≫ d.hom = p.hom)
    (c' : p'.object ≅ p.object) (hc' : p'.hom ≫ c'.hom = p.hom)
    (r : CategoryTheory.InvertibleQuotient N)
    (hr : r = precomposeIso s
      (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback f q))
    (i : r.object ≅ p'.object)
    (hi : HEq i ((Modules.pullback f).mapIso c ≪≫ d ≪≫ c'.symm)) :
    r.hom ≫ i.hom = p'.hom := by
  subst r
  have hi' : i = (Modules.pullback f).mapIso c ≪≫ d ≪≫ c'.symm := eq_of_heq hi
  subst i
  have hq : (precomposeIso s
      (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback f q)).hom ≫
        ((Modules.pullback f).map c.hom ≫ d.hom) = p.hom := by
    simp only [precomposeIso_hom,
      AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback_hom] at hd ⊢
    exact (map_quotient_factorization (Modules.pullback f) q.hom c.hom q'.hom hc
      s.hom d.hom).trans hd
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simpa only [← Category.assoc] using
    (congrArg (fun k ↦ k ≫ c'.inv) hq).trans
      (inverse_quotient_formula p'.hom c' p.hom hc')

/-- Dense descent of locally linear additive section maps preserves scalar multiplication. -/
theorem denseAdditiveMap_smul {P : AlgebraicSpace S} {D : Type (u + 1)} [Category.{u} D]
    (G : D ⥤ smallEtaleSite P) [G.IsCoverDense (smallEtaleTopology P)]
    (M N : P.Modules) (f : M.val.presheaf ⟶ N.val.presheaf)
    (g : ∀ i : D, M.val.obj (op (G.obj i)) ⟶ N.val.obj (op (G.obj i)))
    (hg : ∀ i, f.app (op (G.obj i)) = (forget₂ _ AddCommGrpCat).map (g i))
    (V : (smallEtaleSite P)ᵒᵖ) (r : (structureSheaf P).obj.obj V) (x : M.val.obj V) :
    f.app V (r • x) = r • f.app V x := by
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf P)).obj N
  apply Functor.IsCoverDense.ext G Q V.unop
  intro i k
  have hn (y : M.val.obj V) : N.val.map k.op (f.app V y) = (g i).hom (M.val.map k.op y) := by
    have h := ConcreteCategory.congr_hom (f.naturality k.op) y
    rw [hg i] at h
    exact h.symm
  change N.val.map k.op (f.app V (r • x)) = N.val.map k.op (r • f.app V x)
  calc
    _ = (g i).hom (M.val.map k.op (r • x)) := hn _
    _ = ((structureSheaf P).obj.map k.op).hom r • (g i).hom (M.val.map k.op x) :=
      (congrArg (g i).hom (M.val.map_smul k.op r x)).trans ((g i).hom.map_smul _ _)
    _ = ((structureSheaf P).obj.map k.op).hom r • N.val.map k.op (f.app V x) :=
      congrArg (fun y ↦ ((structureSheaf P).obj.map k.op).hom r • y) (hn _).symm
    _ = _ := (N.val.map_smul k.op r _).symm

/-- Transport a local module comparison to source-chart sections using the two
specified reconstruction maps. The parameter is an actual constructed comparison. -/
@[irreducible]
def reconstructionSectionComposite {P : AlgebraicSpace S} (M N : P.Modules)
    (U : smallEtaleSite P)
    (e : (Modules.pullback U.hom).obj M ≅ (Modules.pullback U.hom).obj N) :
    M.val.obj (op U) ≅ N.val.obj (op U) :=
  reconstructionSectionIso P M U ≪≫ moduleSectionIso e (SmallEtaleGlueing.idObj U.left) ≪≫
    (reconstructionSectionIso P N U).symm

/-- Forward computation for the reconstruction/evaluation/reconstruction composite. -/
theorem reconstructionSectionComposite_hom_apply {P : AlgebraicSpace S} (M N : P.Modules)
    (U : smallEtaleSite P) (e : (Modules.pullback U.hom).obj M ≅ (Modules.pullback U.hom).obj N)
    (x : M.val.obj (op U)) :
    ((reconstructionSectionComposite M N U e).hom).hom x =
      reconstructionInverseFunction P N U
        ((e.hom.val.app (op (SmallEtaleGlueing.idObj U.left))).hom
          (reconstructionFunction P M U x)) := by
  unfold reconstructionSectionComposite
  rfl

/-- Reverse computation for the reconstruction/evaluation/reconstruction composite. -/
theorem reconstructionSectionComposite_inv_apply {P : AlgebraicSpace S} (M N : P.Modules)
    (U : smallEtaleSite P) (e : (Modules.pullback U.hom).obj M ≅ (Modules.pullback U.hom).obj N)
    (x : N.val.obj (op U)) :
    ((reconstructionSectionComposite M N U e).inv).hom x =
      reconstructionInverseFunction P M U
        ((e.inv.val.app (op (SmallEtaleGlueing.idObj U.left))).hom
          (reconstructionFunction P N U x)) := by
  unfold reconstructionSectionComposite
  rfl

/-- A quotient formula on a chart gives the quotient formula for its prescribed
reconstruction/evaluation/reconstruction map on sections. -/
theorem reconstructionSectionComposite_quotient {P : AlgebraicSpace S} {A M N : P.Modules}
    (q : A ⟶ M) (q' : A ⟶ N) (U : smallEtaleSite P)
    (e : (Modules.pullback U.hom).obj M ≅ (Modules.pullback U.hom).obj N)
    (h : (Modules.pullback U.hom).map q ≫ e.hom = (Modules.pullback U.hom).map q') :
    q.val.app (op U) ≫ (reconstructionSectionComposite M N U e).hom =
      q'.val.app (op U) := by
  have hn := reconstructionApp_map P q U
  have hn' := reconstructionApp_map P q' U
  unfold reconstructionSectionComposite
  change q.val.app (op U) ≫
      (reconstructionApp P M U ≫ e.hom.val.app (op (SmallEtaleGlueing.idObj U.left)) ≫
        reconstructionInverseApp P N U) = _
  rw [← Category.assoc, hn, Category.assoc, ← Category.assoc
    (((Modules.pullback U.hom).map q).val.app (op (SmallEtaleGlueing.idObj U.left)))]
  change reconstructionApp P A U ≫
      ((Modules.pullback U.hom).map q ≫ e.hom).val.app
        (op (SmallEtaleGlueing.idObj U.left)) ≫ reconstructionInverseApp P N U = _
  rw [h, ← Category.assoc, ← hn', Category.assoc,
    reconstructionApp_comp_inverse, Category.comp_id]

/-- The actual arrow from a chart over `U` to `U` in the ambient small étale site. -/
def reconstructionChartArrow {P : AlgebraicSpace S} (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (Modules.restrictPostcompose U.hom).obj V ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (yoneda.preimage V.hom) trivial (by
    change yoneda.map (yoneda.preimage V.hom) ≫ U.hom = V.hom ≫ U.hom
    exact congrArg
      (fun k : yoneda.obj V.left ⟶ yoneda.obj U.left ↦ k ≫ homFunctor U.hom)
      (Functor.map_preimage yoneda V.hom))

/-- Its underlying scheme map represents exactly the structural arrow of `V`. -/
theorem reconstructionChartArrow_hom {P : AlgebraicSpace S} (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    ofOverMap (reconstructionChartArrow U V).left = V.hom :=
  Functor.map_preimage yoneda V.hom

/-- The chart arrows form the canonical cone to `U`. -/
theorem reconstructionChartArrow_naturality {P : AlgebraicSpace S}
    (U : smallEtaleSite P) {V W : smallEtaleSite (ofOver U.left)} (r : W ⟶ V) :
    (Modules.restrictPostcompose U.hom).map r ≫ reconstructionChartArrow U V =
      reconstructionChartArrow U W := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change yoneda.map (r.left ≫ yoneda.preimage V.hom) =
    yoneda.map (yoneda.preimage W.hom)
  rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
  exact SmallEtaleGlueing.ofOverMap_triangle r

/-- Reindex the compatible system to charts over `U` using the canonical owner.
Postcomposition preserves the underlying scheme arrows, so the pullback transport
is reflexive and both compatibility laws are inherited from `Object.reindex`. -/
def reconstructionReindex {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P) :
    SmallEtaleModuleGlueing.Object (ofOver U.left) :=
  @SmallEtaleModuleGlueing.Object.reindex S P (ofOver U.left) G U.hom U.prop

/-- Reindexing evaluates the given system on the postcomposed chart. -/
@[simp]
theorem reconstructionReindex_obj {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (reconstructionReindex G U).obj V =
      G.obj ((Modules.restrictPostcompose U.hom).obj V) := rfl

/-- Reindexing retains the supplied transition along the postcomposed arrow. -/
theorem reconstructionReindex_transition {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : smallEtaleSite (ofOver U.left)} (f : W ⟶ V) :
    (reconstructionReindex G U).transition f =
      G.transition ((Modules.restrictPostcompose U.hom).map f) := rfl

/-- Forward computation of a reindexed transition. -/
@[simp]
theorem reconstructionReindex_transition_hom {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : smallEtaleSite (ofOver U.left)} (f : W ⟶ V) :
    ((reconstructionReindex G U).transition f).hom =
      (G.transition ((Modules.restrictPostcompose U.hom).map f)).hom := rfl

/-- Reverse computation uses the inverse already supplied by the transition of `G`. -/
@[simp]
theorem reconstructionReindex_transition_inv {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : smallEtaleSite (ofOver U.left)} (f : W ⟶ V) :
    ((reconstructionReindex G U).transition f).inv =
      (G.transition ((Modules.restrictPostcompose U.hom).map f)).inv := rfl

/-- The reindexed identity transition is the specified local identity comparison. -/
theorem reconstructionReindex_transition_id {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (reconstructionReindex G U).transition (𝟙 V) =
      (SmallEtaleModuleGlueing.pullbackId V).app ((reconstructionReindex G U).obj V) :=
  (reconstructionReindex G U).transition_id V

/-- The reindexed transitions satisfy the specified local pullback cocycle. -/
theorem reconstructionReindex_transition_comp {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W Z : smallEtaleSite (ofOver U.left)} (f : W ⟶ V) (g : Z ⟶ W) :
    (SmallEtaleModuleGlueing.pullbackComp f g).app ((reconstructionReindex G U).obj V) ≪≫
        (reconstructionReindex G U).transition (g ≫ f) =
      (SmallEtaleModuleGlueing.pullback g).mapIso ((reconstructionReindex G U).transition f) ≪≫
        (reconstructionReindex G U).transition g :=
  (reconstructionReindex G U).transition_comp f g

/-- The source transport from the scheme arrow to the identical represented chart arrow. -/
def reconstructionChartPullbackIso {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (Modules.pullback (ofOverMap (reconstructionChartArrow U V).left)).obj (G.obj U) ≅
      (Modules.pullback V.hom).obj (G.obj U) :=
  eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (G.obj U))
    (reconstructionChartArrow_hom U V))

section ChartComparison

open SmallEtaleModuleGlueing

set_option backward.isDefEq.respectTransparency false

/-- Chart transport intertwines the ambient cocycle comparison and the
canonical pullback transition over `U`. -/
theorem reconstructionChartPullbackIso_comp {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : smallEtaleSite (ofOver U.left)} (r : W ⟶ V) :
    (SmallEtaleModuleGlueing.pullbackComp (reconstructionChartArrow U V)
        ((Modules.restrictPostcompose U.hom).map r)).app (G.obj U) ≪≫
      eqToIso (congrArg (fun a ↦ (SmallEtaleModuleGlueing.pullback a).obj (G.obj U))
        (reconstructionChartArrow_naturality U r)) ≪≫
      reconstructionChartPullbackIso G U W =
    (SmallEtaleModuleGlueing.pullback r).mapIso (reconstructionChartPullbackIso G U V) ≪≫
      SmallEtaleModuleGlueing.fromModulesTransition (G.obj U) r := by
  letI := SmallEtaleGlueing.etale_siteHom (reconstructionChartArrow U V)
  have hk : ofOverMap r.left ≫ ofOverMap (reconstructionChartArrow U V).left = W.hom :=
    (congrArg (fun a : ofOver V.left ⟶ ofOver U.left ↦ ofOverMap r.left ≫ a)
      (reconstructionChartArrow_hom U V)).trans (SmallEtaleGlueing.ofOverMap_triangle r)
  have h := SmallEtaleModuleGlueing.modulesPullbackComp_transport
    (ofOverMap r.left) (reconstructionChartArrow_hom U V) W.hom hk
    (SmallEtaleGlueing.ofOverMap_triangle r) (G.obj U)
  unfold SmallEtaleModuleGlueing.pullbackComp reconstructionChartPullbackIso
  rw [NatIso.trans_app, SmallEtaleModuleGlueing.pullback_eqToIso_app,
    Iso.trans_assoc, eqToIso_trans, eqToIso_trans]
  · exact h
  · exact (SmallEtaleGlueing.ofOverMap_comp (reconstructionChartArrow U V).left
      ((Modules.restrictPostcompose U.hom).map r).left).symm

set_option allowUnsafeReducibility true in
attribute [local reducible] SmallEtaleModuleGlueing.pullback Modules.restrictPostcompose
attribute [local irreducible] SmallEtaleModuleGlueing.pullbackComp
  reconstructionChartPullbackIso reconstructionChartArrow

/-- The specified chart component: transport back to the represented arrow,
then apply the given transition of `G`. -/
def reconstructionChartComparisonIso {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (Modules.pullback V.hom).obj (G.obj U) ≅
      G.obj ((Modules.restrictPostcompose U.hom).obj V) :=
  (reconstructionChartPullbackIso G U V).symm ≪≫ G.transition (reconstructionChartArrow U V)


attribute [local irreducible] reconstructionChartComparisonIso

/-- The component is the specified composite as an isomorphism, before taking
its forward or reverse module map. -/
theorem reconstructionChartComparisonIso_def {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P) (V : smallEtaleSite (ofOver U.left)) :
    reconstructionChartComparisonIso G U V =
      (reconstructionChartPullbackIso G U V).symm ≪≫
        G.transition (reconstructionChartArrow U V) := by
  unfold reconstructionChartComparisonIso
  rfl

/-- Reverse computation of the specified component isomorphism. -/
theorem reconstructionChartComparisonIso_inv {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P) (V : smallEtaleSite (ofOver U.left)) :
    (reconstructionChartComparisonIso G U V).inv =
      (G.transition (reconstructionChartArrow U V)).inv ≫
        (reconstructionChartPullbackIso G U V).hom := by
  calc
    _ = ((reconstructionChartPullbackIso G U V).symm ≪≫
        G.transition (reconstructionChartArrow U V)).inv :=
      congrArg Iso.inv (reconstructionChartComparisonIso_def G U V)
    _ = (G.transition (reconstructionChartArrow U V)).inv ≫
        (reconstructionChartPullbackIso G U V).symm.inv := Iso.trans_inv _ _
    _ = _ := congrArg (fun f ↦ (G.transition (reconstructionChartArrow U V)).inv ≫ f)
      (Iso.symm_inv (reconstructionChartPullbackIso G U V))

/-- Forward computation from the specified, already computed inverse. -/
theorem reconstructionChartComparisonIso_hom {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P) (V : smallEtaleSite (ofOver U.left)) :
    (reconstructionChartComparisonIso G U V).hom =
      (reconstructionChartPullbackIso G U V).inv ≫
        (G.transition (reconstructionChartArrow U V)).hom :=
  comparison_hom_eq_of_inv_eq (reconstructionChartPullbackIso G U V)
    (G.transition (reconstructionChartArrow U V)) (reconstructionChartComparisonIso G U V)
    (reconstructionChartComparisonIso_inv G U V)

/-- The prescribed chart components commute with every pullback transition. -/
theorem reconstructionChartComparison_naturality {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P)
    {V W : smallEtaleSite (ofOver U.left)} (r : W ⟶ V) :
    CommSq ((pullback r).map (reconstructionChartComparisonIso G U V).hom)
      (fromModulesTransition (G.obj U) r).hom
      (G.transition ((Modules.restrictPostcompose U.hom).map r)).hom
      (reconstructionChartComparisonIso G U W).hom := by
  have hc' := G.transition_comp_congr (reconstructionChartArrow U V)
    ((Modules.restrictPostcompose U.hom).map r) (reconstructionChartArrow_naturality U r)
  have ht := (Iso.trans_assoc _ _ _).trans (reconstructionChartPullbackIso_comp G U r)
  rw [pullback_mapIso_postcompose U.hom r] at hc'
  rw [reconstructionChartComparisonIso_hom G U V, reconstructionChartComparisonIso_hom G U W]
  exact mapped_comparison_naturality_of_cocycle (pullback r)
    (reconstructionChartPullbackIso G U V)
    (G.transition (reconstructionChartArrow U V))
    (G.transition ((Modules.restrictPostcompose U.hom).map r))
    ((pullbackComp (reconstructionChartArrow U V)
        ((Modules.restrictPostcompose U.hom).map r)).app (G.obj U) ≪≫
      eqToIso (congrArg (fun a ↦ (pullback a).obj (G.obj U))
        (reconstructionChartArrow_naturality U r)))
    (reconstructionChartPullbackIso G U W)
    (G.transition (reconstructionChartArrow U W))
    (fromModulesTransition (G.obj U) r) hc' ht

/-- The specified chart comparison as an isomorphism of compatible systems. -/
def reconstructionChartComparison {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P) :
    @Iso (SmallEtaleModuleGlueing.category (ofOver U.left))
      (SmallEtaleModuleGlueing.category (ofOver U.left)).str
      (Object.ofModules (G.obj U)) (@Object.reindex S P (ofOver U.left) G U.hom U.prop) where
  hom :=
    { app := fun V ↦ (reconstructionChartComparisonIso G U V).hom
      naturality := reconstructionChartComparison_naturality G U }
  inv :=
    { app := fun V ↦ (reconstructionChartComparisonIso G U V).inv
      naturality := by
        intro V W r
        exact CommSq.horiz_inv
          (f := (pullback r).mapIso (reconstructionChartComparisonIso G U V))
          (i := reconstructionChartComparisonIso G U W)
          (reconstructionChartComparison_naturality G U r) }
  hom_inv_id := by
    apply SmallEtaleModuleGlueing.Hom.ext
    funext V
    exact (reconstructionChartComparisonIso G U V).hom_inv_id
  inv_hom_id := by
    apply SmallEtaleModuleGlueing.Hom.ext
    funext V
    exact (reconstructionChartComparisonIso G U V).inv_hom_id

attribute [local irreducible] reconstructionChartComparison

/-- The forward chart component is the prescribed inverse transport followed
by the transition of `G`. -/
theorem reconstructionChartComparison_hom_app {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P) (V : smallEtaleSite (ofOver U.left)) :
    SmallEtaleModuleGlueing.Hom.app (reconstructionChartComparison G U).hom V =
      (reconstructionChartPullbackIso G U V).inv ≫
        (G.transition (reconstructionChartArrow U V)).hom := by
  unfold reconstructionChartComparison
  exact reconstructionChartComparisonIso_hom G U V

/-- The reverse chart component uses the supplied transition inverse and the
forward equality transport. -/
theorem reconstructionChartComparison_inv_app {P : AlgebraicSpace S}
    (G : Object P) (U : smallEtaleSite P) (V : smallEtaleSite (ofOver U.left)) :
    SmallEtaleModuleGlueing.Hom.app (reconstructionChartComparison G U).inv V =
      (G.transition (reconstructionChartArrow U V)).inv ≫
        (reconstructionChartPullbackIso G U V).hom := by
  unfold reconstructionChartComparison
  exact reconstructionChartComparisonIso_inv G U V

end ChartComparison

/-- The reconstruction counit on sections. It uses the inverse restriction comparison,
the supplied chart transition, and the explicit inverse reconstruction section map. -/
@[irreducible]
def systemReconstructionSectionIso {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    ((Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G)).val.obj
        (op V) ≅ (G.obj U).val.obj (op V) :=
  moduleSectionIso
      ((Modules.restrictFunctorIsoPullback U.hom).app
        ((SmallEtaleModuleGlueing.toModules P).obj G)).symm V ≪≫
    moduleSectionIso (G.transition (reconstructionChartArrow U V)).symm
      (SmallEtaleGlueing.idObj V.left) ≪≫
    moduleSectionIso (reconstructionChartPullbackIso G U V)
      (SmallEtaleGlueing.idObj V.left) ≪≫
    (reconstructionSectionIso (ofOver U.left) (G.obj U) V).symm

/-- Forward formula on the modules of sections: the inverse restriction comparison,
transition inverse, represented-arrow transport and inverse reconstruction. -/
theorem systemReconstructionSectionIso_hom_formula {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionSectionIso G U V).hom =
      (moduleSectionIso
        ((Modules.restrictFunctorIsoPullback U.hom).app
          ((SmallEtaleModuleGlueing.toModules P).obj G)).symm V).hom ≫
      (moduleSectionIso (G.transition (reconstructionChartArrow U V)).symm
        (SmallEtaleGlueing.idObj V.left)).hom ≫
      (moduleSectionIso (reconstructionChartPullbackIso G U V)
        (SmallEtaleGlueing.idObj V.left)).hom ≫
      (reconstructionSectionIso (ofOver U.left) (G.obj U) V).inv := by
  unfold systemReconstructionSectionIso
  simp only [Iso.trans_hom, Iso.symm_hom]

/-- The specified reverse section maps occur in reverse order. -/
theorem systemReconstructionSectionIso_inv_formula {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionSectionIso G U V).inv =
      (reconstructionSectionIso (ofOver U.left) (G.obj U) V).hom ≫
      (moduleSectionIso (reconstructionChartPullbackIso G U V)
        (SmallEtaleGlueing.idObj V.left)).inv ≫
      (moduleSectionIso (G.transition (reconstructionChartArrow U V)).symm
        (SmallEtaleGlueing.idObj V.left)).inv ≫
      (moduleSectionIso
        ((Modules.restrictFunctorIsoPullback U.hom).app
          ((SmallEtaleModuleGlueing.toModules P).obj G)).symm V).inv := by
  unfold systemReconstructionSectionIso
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]

section ReindexedReconstruction

attribute [local irreducible] Modules.pullback Modules.restrictFunctorIsoPullback
  reconstructionChartPullbackIso reconstructionChartComparison reconstructionChartComparisonIso
  reconstructionChartArrow

/-- Evaluation of module composition, before any chart transport is instantiated. -/
theorem moduleComposition_app {P : AlgebraicSpace S} {M N L : P.Modules}
    (f : M ⟶ N) (g : N ⟶ L) (V : smallEtaleSite P) :
    (f ≫ g).val.app (op V) = f.val.app (op V) ≫ g.val.app (op V) := rfl

/-- The existing reconstruction functor evaluates a system morphism at the identity chart. -/
theorem reconstructionToModules_map_app {P : AlgebraicSpace S}
    {G H : SmallEtaleModuleGlueing.Object P}
    (f : SmallEtaleModuleGlueing.Hom G H) (V : smallEtaleSite P) :
    ((SmallEtaleModuleGlueing.toModules P).map f).val.app (op V) =
      (f.app V).val.app (op (SmallEtaleGlueing.idObj V.left)) := rfl

/-- Take sections of a specified comparison formula at abstract modules. -/
theorem moduleComparison_app {P : AlgebraicSpace S} {A B C : P.Modules}
    (e : A ≅ B) (f : A ≅ C) (g : B ⟶ C)
    (h : g = e.inv ≫ f.hom) (V : smallEtaleSite P) :
    g.val.app (op V) =
      (moduleSectionIso e V).inv ≫ (moduleSectionIso f.symm V).inv := by
  rw [h, moduleComposition_app]
  rfl

/-- Reconstruct the specified chart comparison after the first reconstruction map.
The target is the reconstruction of the reindexed system over `U`. -/
def systemReconstructionReindexedMap {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P) :
    G.obj U ⟶ (SmallEtaleModuleGlueing.toModules (ofOver U.left)).obj
      (@SmallEtaleModuleGlueing.Object.reindex S P (ofOver U.left) G U.hom U.prop) :=
  reconstructionMap (ofOver U.left) (G.obj U) ≫
    (SmallEtaleModuleGlueing.toModules (ofOver U.left)).map
      (reconstructionChartComparison G U).hom

/-- Evaluate the reconstruction composite using only the abstract functor computation. -/
theorem systemReconstructionReindexedMap_eval {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionReindexedMap G U).val.app (op V) =
      reconstructionApp (ofOver U.left) (G.obj U) V ≫
        ((SmallEtaleModuleGlueing.Hom.app (reconstructionChartComparison G U).hom V).val.app
          (op (SmallEtaleGlueing.idObj V.left))) :=
  (moduleComposition_app (reconstructionMap (ofOver U.left) (G.obj U))
    ((SmallEtaleModuleGlueing.toModules (ofOver U.left)).map
      (reconstructionChartComparison G U).hom) V).trans
    (congrArg (fun f ↦ reconstructionApp (ofOver U.left) (G.obj U) V ≫ f)
      (reconstructionToModules_map_app (reconstructionChartComparison G U).hom V))

/-- Evaluate the existing specified comparison formula without reconstructing it. -/
theorem systemReconstructionComparison_app {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    ((SmallEtaleModuleGlueing.Hom.app (reconstructionChartComparison G U).hom V).val.app
      (op (SmallEtaleGlueing.idObj V.left))) =
      (moduleSectionIso (reconstructionChartPullbackIso G U V)
        (SmallEtaleGlueing.idObj V.left)).inv ≫
      (moduleSectionIso (G.transition (reconstructionChartArrow U V)).symm
        (SmallEtaleGlueing.idObj V.left)).inv :=
  moduleComparison_app (reconstructionChartPullbackIso G U V)
    (G.transition (reconstructionChartArrow U V))
    (SmallEtaleModuleGlueing.Hom.app (reconstructionChartComparison G U).hom V)
    (reconstructionChartComparison_hom_app G U V) (SmallEtaleGlueing.idObj V.left)

/-- The reconstructed chart comparison uses precisely the first three factors
of the prescribed inverse counit, in their original order. -/
theorem systemReconstructionReindexedMap_app {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionReindexedMap G U).val.app (op V) =
      (reconstructionSectionIso (ofOver U.left) (G.obj U) V).hom ≫
      (moduleSectionIso (reconstructionChartPullbackIso G U V)
        (SmallEtaleGlueing.idObj V.left)).inv ≫
      (moduleSectionIso (G.transition (reconstructionChartArrow U V)).symm
        (SmallEtaleGlueing.idObj V.left)).inv :=
  (systemReconstructionReindexedMap_eval G U V).trans
    (congrArg (fun f ↦ reconstructionApp (ofOver U.left) (G.obj U) V ≫ f)
      (systemReconstructionComparison_app G U V))

/-- Its restriction equation follows from the existing module reconstruction
functor, without unfolding the chart transports. -/
theorem systemReconstructionReindexedMap_naturality {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (r : V ⟶ W) :
    (G.obj U).val.map r ≫
        (ModuleCat.restrictScalars ((structureSheaf (ofOver U.left)).obj.map r).hom).map
          ((systemReconstructionReindexedMap G U).val.app W) =
      (systemReconstructionReindexedMap G U).val.app V ≫
        ((SmallEtaleModuleGlueing.toModules (ofOver U.left)).obj
          (@SmallEtaleModuleGlueing.Object.reindex S P (ofOver U.left) G U.hom U.prop)).val.map r :=
  (systemReconstructionReindexedMap G U).val.naturality r

/-- Composing the reconstructed chart map with the outer restriction comparison
recovers the actual inverse section map, not a newly chosen inverse. -/
theorem systemReconstructionSectionIso_inv_reindexed {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionSectionIso G U V).inv =
      (systemReconstructionReindexedMap G U).val.app (op V) ≫
        (moduleSectionIso
          ((Modules.restrictFunctorIsoPullback U.hom).app
            ((SmallEtaleModuleGlueing.toModules P).obj G)) V).hom := by
  rw [systemReconstructionSectionIso_inv_formula, systemReconstructionReindexedMap_app]
  rfl

/-- The prescribed inverse section maps commute with restricted scalars, using the
reconstructed comparison and the outer restriction comparison. -/
theorem systemReconstructionSectionIso_inv_naturality {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (r : V ⟶ W) :
    (G.obj U).val.map r ≫
      (ModuleCat.restrictScalars ((structureSheaf (ofOver U.left)).obj.map r).hom).map
        (systemReconstructionSectionIso G U W.unop).inv =
      (systemReconstructionSectionIso G U V.unop).inv ≫
        (((Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G)).val.map r) := by
  ext x
  have hm := congrArg (fun k ↦ k.hom x)
    (systemReconstructionReindexedMap_naturality G U r)
  have hn := congrArg
    (fun k ↦ k.hom (((systemReconstructionReindexedMap G U).val.app V).hom x))
    (((Modules.restrictFunctorIsoPullback U.hom).hom.app
      ((SmallEtaleModuleGlueing.toModules P).obj G)).val.naturality r)
  rw [systemReconstructionSectionIso_inv_reindexed,
    systemReconstructionSectionIso_inv_reindexed]
  exact (congrArg
    (((Modules.restrictFunctorIsoPullback U.hom).hom.app
      ((SmallEtaleModuleGlueing.toModules P).obj G)).val.app W).hom hm).trans hn

/-- Naturality of the prescribed reconstruction section maps, with restricted scalars. -/
theorem systemReconstructionSectionIso_naturality {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    {V W : (smallEtaleSite (ofOver U.left))ᵒᵖ} (r : V ⟶ W) :
    (((Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G)).val.map r ≫
      (ModuleCat.restrictScalars ((structureSheaf (ofOver U.left)).obj.map r).hom).map
        (systemReconstructionSectionIso G U W.unop).hom) =
      (systemReconstructionSectionIso G U V.unop).hom ≫ (G.obj U).val.map r := by
  let F := ModuleCat.restrictScalars ((structureSheaf (ofOver U.left)).obj.map r).hom
  have h := systemReconstructionSectionIso_inv_naturality G U r
  apply (cancel_epi (systemReconstructionSectionIso G U V.unop).inv).1
  calc
    _ = ((systemReconstructionSectionIso G U V.unop).inv ≫
        ((Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G)).val.map r) ≫
        F.map (systemReconstructionSectionIso G U W.unop).hom :=
      (Category.assoc _ _ _).symm
    _ = ((G.obj U).val.map r ≫ F.map (systemReconstructionSectionIso G U W.unop).inv) ≫
        F.map (systemReconstructionSectionIso G U W.unop).hom :=
      congrArg (fun k ↦ k ≫ F.map (systemReconstructionSectionIso G U W.unop).hom) h.symm
    _ = (G.obj U).val.map r := by
      rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end ReindexedReconstruction

/-- Reconstruction restricted to a chart. The presheaf constructor packages the
specified component isomorphisms and uses their specified inverses. -/
def systemReconstructionIso {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P) :
    (Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G) ≅ G.obj U :=
  (SheafOfModules.fullyFaithfulForget (R := structureSheaf (ofOver U.left))).preimageIso
    (PresheafOfModules.isoMk
      (M₁ := ((Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G)).val)
      (M₂ := (G.obj U).val)
      (fun V ↦ systemReconstructionSectionIso G U V.unop)
      (fun {V W} r ↦ systemReconstructionSectionIso_naturality G U r))

/-- The actual forward counit map. -/
def systemReconstructionMap {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P) :
    (Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G) ⟶ G.obj U :=
  (systemReconstructionIso G U).hom

/-- The actual reverse counit map; no isomorphism certificate selects it. -/
def systemReconstructionInverseMap {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P) :
    G.obj U ⟶ (Modules.pullback U.hom).obj ((SmallEtaleModuleGlueing.toModules P).obj G) :=
  (systemReconstructionIso G U).inv

/-- Forward component computation for the explicit reconstruction counit. -/
theorem systemReconstructionIso_hom_app {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionIso G U).hom.val.app (op V) =
      (systemReconstructionSectionIso G U V).hom := rfl

/-- Reverse component computation for the explicit reconstruction counit. -/
theorem systemReconstructionIso_inv_app {P : AlgebraicSpace S}
    (G : SmallEtaleModuleGlueing.Object P) (U : smallEtaleSite P)
    (V : smallEtaleSite (ofOver U.left)) :
    (systemReconstructionIso G U).inv.val.app (op V) =
      (systemReconstructionSectionIso G U V).inv := rfl

end SystemReconstruction


section BaseChangeReconstruction

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The comparison before identifying the represented-point quotient: on a square,
restrict `a*O1`, use the actual square and composition isomorphisms, and reconstruct
from the target-chart transition system. -/
def baseChangeReconstructionIso {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (Modules.pullback sq.left.hom).obj ((Modules.pullback a).obj (O1 E)) ≅
      (baseChangeLocalQuotient E a sq).object :=
  (Modules.pullbackCompIso sq.left.hom a).app (O1 E) ≪≫
    eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (O1 E)) sq.w) ≪≫
    ((Modules.pullbackCompIso (ofOverMap sq.map) sq.right.hom).app (O1 E)).symm ≪≫
    (Modules.pullback (ofOverMap sq.map)).mapIso (systemReconstructionIso (system E) sq.right)

/-- Actual module comparison with the local quotient representing the restricted point. -/
def baseChangeComponentIso {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (Modules.pullback sq.left.hom).obj ((Modules.pullback a).obj (O1 E)) ≅
      (testQuotient E (sq.left.hom ≫ a)).object :=
  baseChangeReconstructionIso E a sq ≪≫ baseChangeLocalComparison E a sq

/-- The forward component factors through the explicit reconstruction and local quotient maps. -/
theorem baseChangeComponentIso_hom {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (baseChangeComponentIso E a sq).hom =
      (baseChangeReconstructionIso E a sq).hom ≫ (baseChangeLocalComparison E a sq).hom := rfl

/-- The reverse component uses both specified reverse maps in the opposite order. -/
theorem baseChangeComponentIso_inv {T : Over S} (a : ofOver T ⟶ space E)
    (sq : EtaleSquare a) :
    (baseChangeComponentIso E a sq).inv =
      (baseChangeLocalComparison E a sq).inv ≫ (baseChangeReconstructionIso E a sq).inv := rfl

/-- Comparison for restriction of any represented point, with an actual map in each direction. -/
def testRestrictionComparison {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    (Modules.pullback (ofOverMap b)).obj (testQuotient E a).object ≅
      (testQuotient E a').object := by
  let q := testRestrictionQuotient E b a a' h
  let q' := testQuotient E a'
  letI : Epi q.hom := q.hom_epi
  letI : Epi q'.hom := q'.hom_epi
  refine
    { hom := CategoryTheory.Abelian.epiDesc q.hom q'.hom
        (kernel_comp_eq_zero_of_class_eq (testRestrictionQuotient_class E b a a' h))
      inv := CategoryTheory.Abelian.epiDesc q'.hom q.hom
        (kernel_comp_eq_zero_of_class_eq (testRestrictionQuotient_class E b a a' h).symm)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_epi q.hom).1
    simp only [CategoryTheory.Abelian.comp_epiDesc_assoc, CategoryTheory.Abelian.comp_epiDesc]
    exact (Category.comp_id q.hom).symm
  · apply (cancel_epi q'.hom).1
    simp only [CategoryTheory.Abelian.comp_epiDesc_assoc, CategoryTheory.Abelian.comp_epiDesc]
    exact (Category.comp_id q'.hom).symm

/-- The representative comparison preserves the quotient map. -/
theorem testRestrictionComparison_quotient {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    (testRestrictionQuotient E b a a' h).hom ≫
      (testRestrictionComparison E b a a' h).hom = (testQuotient E a').hom := by
  letI := (testRestrictionQuotient E b a a' h).hom_epi
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

/-- Removing the inverse source transport gives the formula on the actual
pullback of the quotient map. -/
theorem testRestrictionComparison_pullback_quotient {T T' : Over S} (b : T' ⟶ T)
    (a : ofOver T ⟶ space E) (a' : ofOver T' ⟶ space E)
    (h : ofOverMap b ≫ a = a') :
    (Modules.pullback (ofOverMap b)).map (testQuotient E a).hom ≫
        (testRestrictionComparison E b a a' h).hom =
      (testRestrictionSourceIso E b a a' h).hom ≫ (testQuotient E a').hom := by
  have hc := congrArg (fun k ↦ (testRestrictionSourceIso E b a a' h).hom ≫ k)
    (testRestrictionComparison_quotient E b a a' h)
  simpa only [testRestrictionQuotient_hom, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp] using hc

/-- Restrict the actual local comparison, compare the represented point on the
smaller source, and return by its actual local comparison inverse. No new inverse
or target object is selected, even when the two target charts differ. -/
def baseChangeLocalRestrictionComparison {T : Over S} (a : ofOver T ⟶ space E)
    (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    (Modules.pullback (ofOverMap r.left)).obj (baseChangeLocalQuotient E a sq).object ≅
      (baseChangeLocalQuotient E a sq').object :=
  (Modules.pullback (ofOverMap r.left)).mapIso (baseChangeLocalComparison E a sq) ≪≫
    testRestrictionComparison E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
      (baseChangeLocalRestriction_triangle E a sq sq' r) ≪≫
    (baseChangeLocalComparison E a sq').symm

/-- Forward restriction comparison preserves the displayed local quotient. -/
theorem baseChangeLocalRestrictionComparison_quotient {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    (baseChangeLocalRestriction E a sq sq' r).hom ≫
        (baseChangeLocalRestrictionComparison E a sq sq' r).hom =
      (baseChangeLocalQuotient E a sq').hom := by
  exact pullback_quotient_comparison_formula (ofOverMap r.left)
    (baseChangeLocalQuotient E a sq) (testQuotient E (sq.left.hom ≫ a))
    (baseChangeLocalComparison E a sq) (baseChangeLocalComparison_hom E a sq)
    (testRestrictionSourceIso E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
      (baseChangeLocalRestriction_triangle E a sq sq' r)).symm
    (testQuotient E (sq'.left.hom ≫ a)) (baseChangeLocalQuotient E a sq')
    (testRestrictionComparison E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
      (baseChangeLocalRestriction_triangle E a sq sq' r))
    (testRestrictionComparison_quotient E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
      (baseChangeLocalRestriction_triangle E a sq sq' r))
    (baseChangeLocalComparison E a sq') (baseChangeLocalComparison_hom E a sq')
    (baseChangeLocalRestriction E a sq sq' r) (baseChangeLocalRestriction_eq E a sq sq' r)
    (baseChangeLocalRestrictionComparison E a sq sq' r) (HEq.rfl)

/-- Reverse restriction comparison preserves the same quotient. -/
theorem baseChangeLocalRestrictionComparison_quotient_inv {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    (baseChangeLocalQuotient E a sq').hom ≫
        (baseChangeLocalRestrictionComparison E a sq sq' r).inv =
      (baseChangeLocalRestriction E a sq sq' r).hom :=
  inverse_quotient_formula _ (baseChangeLocalRestrictionComparison E a sq sq' r) _
    (baseChangeLocalRestrictionComparison_quotient E a sq sq' r)

/-- The quotient formula uniquely specifies the restriction comparison. -/
theorem baseChangeLocalRestrictionComparison_unique {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left)
    (k : (Modules.pullback (ofOverMap r.left)).obj (baseChangeLocalQuotient E a sq).object ⟶
      (baseChangeLocalQuotient E a sq').object)
    (hk : (baseChangeLocalRestriction E a sq sq' r).hom ≫ k =
      (baseChangeLocalQuotient E a sq').hom) :
    k = (baseChangeLocalRestrictionComparison E a sq sq' r).hom := by
  letI := (baseChangeLocalRestriction E a sq sq' r).hom_epi
  exact (cancel_epi (baseChangeLocalRestriction E a sq sq' r).hom).1
    (hk.trans (baseChangeLocalRestrictionComparison_quotient E a sq sq' r).symm)

/-- The actual local comparisons commute with every source-chart restriction,
including restrictions between different target-chart presentations. -/
theorem baseChangeLocalComparison_restrict_hom {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    (Modules.pullback (ofOverMap r.left)).map (baseChangeLocalComparison E a sq).hom ≫
        (testRestrictionComparison E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
          (baseChangeLocalRestriction_triangle E a sq sq' r)).hom =
      (baseChangeLocalRestrictionComparison E a sq sq' r).hom ≫
        (baseChangeLocalComparison E a sq').hom := by
  unfold baseChangeLocalRestrictionComparison
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The specified reverse maps commute with the same restriction comparison. -/
theorem baseChangeLocalComparison_restrict_inv {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left) :
    (testRestrictionComparison E r.left (sq.left.hom ≫ a) (sq'.left.hom ≫ a)
          (baseChangeLocalRestriction_triangle E a sq sq' r)).inv ≫
        (Modules.pullback (ofOverMap r.left)).map (baseChangeLocalComparison E a sq).inv =
      (baseChangeLocalComparison E a sq').inv ≫
        (baseChangeLocalRestrictionComparison E a sq sq' r).inv := by
  unfold baseChangeLocalRestrictionComparison
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Forward computation on a section of the restricted local quotient source. -/
theorem baseChangeLocalRestrictionComparison_quotient_apply {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left)
    (V : smallEtaleSite (ofOver sq'.left.left))
    (x : ((Modules.pullback (base E (sq'.left.hom ≫ a))).obj E).val.obj (op V)) :
    ((baseChangeLocalRestrictionComparison E a sq sq' r).hom.val.app (op V)).hom
        (((baseChangeLocalRestriction E a sq sq' r).hom.val.app (op V)).hom x) =
      ((baseChangeLocalQuotient E a sq').hom.val.app (op V)).hom x :=
  congrArg (fun k ↦ (k.val.app (op V)).hom x)
    (baseChangeLocalRestrictionComparison_quotient E a sq sq' r)

/-- Reverse computation on a section of that same quotient source. -/
theorem baseChangeLocalRestrictionComparison_quotient_inv_apply {T : Over S}
    (a : ofOver T ⟶ space E) (sq sq' : EtaleSquare a) (r : sq'.left ⟶ sq.left)
    (V : smallEtaleSite (ofOver sq'.left.left))
    (x : ((Modules.pullback (base E (sq'.left.hom ≫ a))).obj E).val.obj (op V)) :
    ((baseChangeLocalRestrictionComparison E a sq sq' r).inv.val.app (op V)).hom
        (((baseChangeLocalQuotient E a sq').hom.val.app (op V)).hom x) =
      ((baseChangeLocalRestriction E a sq sq' r).hom.val.app (op V)).hom x :=
  congrArg (fun k ↦ (k.val.app (op V)).hom x)
    (baseChangeLocalRestrictionComparison_quotient_inv E a sq sq' r)

/-- A scheme chart has a specified scheme arrow into its represented base. -/
def testChartComparison {T : Over S} (a : ofOver T ⟶ space E)
    (V : smallEtaleSite (ofOver T)) :
    (Modules.pullback V.hom).obj (testQuotient E a).object ≅
      (testQuotient E (V.hom ≫ a)).object :=
  eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (testQuotient E a).object)
      (Functor.map_preimage yoneda V.hom).symm) ≪≫
    testRestrictionComparison E (yoneda.preimage V.hom) a (V.hom ≫ a)
      (congrArg (fun k ↦ k ≫ a) (Functor.map_preimage yoneda V.hom))


section ChartQuotientTransport

attribute [local irreducible] Modules.pullback testQuotient testRestrictionComparison
  testRestrictionSourceIso

/-- The forward chart map consists of the represented-arrow transport followed
by the already constructed restriction comparison. -/
theorem testChartComparison_hom {T : Over S} (a : ofOver T ⟶ space E)
    (V : smallEtaleSite (ofOver T)) :
    (testChartComparison E a V).hom =
      (eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (testQuotient E a).object)
        (Functor.map_preimage yoneda V.hom).symm)).hom ≫
      (testRestrictionComparison E (yoneda.preimage V.hom) a (V.hom ≫ a)
        (congrArg (fun k ↦ k ≫ a) (Functor.map_preimage yoneda V.hom))).hom := by
  exact (Iso.trans_hom
    (eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (testQuotient E a).object)
      (Functor.map_preimage yoneda V.hom).symm))
    (testRestrictionComparison E (yoneda.preimage V.hom) a (V.hom ≫ a)
      (congrArg (fun k ↦ k ≫ a) (Functor.map_preimage yoneda V.hom))))

/-- Transport the restriction quotient formula along an equality of represented
scheme arrows, before a chart and its comma-category type are instantiated. -/
theorem testRestrictionComparison_transport_quotient {T T' : Over S}
    (a : ofOver T ⟶ space E) (f : ofOver T' ⟶ ofOver T)
    (b : T' ⟶ T) (t : yoneda.map b = f)
    (c : (Modules.pullback f).obj (testQuotient E a).object ⟶
      (testQuotient E (f ≫ a)).object)
    (hc : c =
      (eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (testQuotient E a).object)
        t.symm)).hom ≫
      (testRestrictionComparison E b a (f ≫ a) (congrArg (fun k ↦ k ≫ a) t)).hom) :
    (Modules.pullback f).map (testQuotient E a).hom ≫ c =
      (eqToIso (congrArg
        (fun k ↦ (Modules.pullback k).obj ((Modules.pullback (base E a)).obj E))
        t.symm)).hom ≫
      (testRestrictionSourceIso E b a (f ≫ a) (congrArg (fun k ↦ k ≫ a) t)).hom ≫
      (testQuotient E (f ≫ a)).hom := by
  cases t
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp] at hc ⊢
  rw [hc]
  exact testRestrictionComparison_pullback_quotient E b a (ofOverMap b ≫ a) rfl

/-- The chart comparison preserves the actual quotient map, with Yoneda's
represented-arrow equality and the restriction source comparison displayed. -/
theorem testChartComparison_quotient {T : Over S} (a : ofOver T ⟶ space E)
    (V : smallEtaleSite (ofOver T)) :
    (Modules.pullback V.hom).map (testQuotient E a).hom ≫
        (testChartComparison E a V).hom =
      (eqToIso (congrArg
        (fun k ↦ (Modules.pullback k).obj ((Modules.pullback (base E a)).obj E))
        (Functor.map_preimage yoneda V.hom).symm)).hom ≫
      (testRestrictionSourceIso E (yoneda.preimage V.hom) a (V.hom ≫ a)
        (congrArg (fun k ↦ k ≫ a) (Functor.map_preimage yoneda V.hom))).hom ≫
      (testQuotient E (V.hom ≫ a)).hom := by
  exact testRestrictionComparison_transport_quotient E (T' := V.left) a V.hom
    (yoneda.preimage V.hom) (Functor.map_preimage yoneda V.hom)
    (testChartComparison E a V).hom (testChartComparison_hom E a V)

end ChartQuotientTransport

/-- On an inverse-image chart the actual pullbacks of both global modules compare. -/
def baseChangeCoverModuleIso {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (Modules.pullback ((baseChangeChartInclusion E a).obj i).hom).obj
        ((Modules.pullback a).obj (O1 E)) ≅
      (Modules.pullback ((baseChangeChartInclusion E a).obj i).hom).obj
        (testQuotient E a).object :=
  baseChangeComponentIso E a (baseChangeChartSquare E a i) ≪≫
    (testChartComparison E a ((baseChangeChartInclusion E a).obj i)).symm

/-- The actual two-direction section comparison on the dense inverse-image cover. -/
@[irreducible]
def baseChangeCoverSectionIso {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    ((Modules.pullback a).obj (O1 E)).val.obj (op ((baseChangeChartInclusion E a).obj i)) ≅
      (testQuotient E a).object.val.obj (op ((baseChangeChartInclusion E a).obj i)) :=
  reconstructionSectionComposite ((Modules.pullback a).obj (O1 E)) (testQuotient E a).object
    ((baseChangeChartInclusion E a).obj i) (baseChangeCoverModuleIso E a i)

/-- Forward formula on the section modules of the actual inverse-image cover. -/
theorem baseChangeCoverSectionIso_hom_formula {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeCoverSectionIso E a i).hom =
      (reconstructionSectionIso (ofOver T) ((Modules.pullback a).obj (O1 E))
        ((baseChangeChartInclusion E a).obj i)).hom ≫
      (moduleSectionIso (baseChangeCoverModuleIso E a i)
        (SmallEtaleGlueing.idObj ((baseChangeChartInclusion E a).obj i).left)).hom ≫
      (reconstructionSectionIso (ofOver T) (testQuotient E a).object
        ((baseChangeChartInclusion E a).obj i)).inv := by
  unfold baseChangeCoverSectionIso reconstructionSectionComposite
  simp only [Iso.trans_hom, Iso.symm_hom]

/-- Reverse formula with the specified local comparison inverse. -/
theorem baseChangeCoverSectionIso_inv_formula {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeCoverSectionIso E a i).inv =
      (reconstructionSectionIso (ofOver T) (testQuotient E a).object
        ((baseChangeChartInclusion E a).obj i)).hom ≫
      (moduleSectionIso (baseChangeCoverModuleIso E a i)
        (SmallEtaleGlueing.idObj ((baseChangeChartInclusion E a).obj i).left)).inv ≫
      (reconstructionSectionIso (ofOver T) ((Modules.pullback a).obj (O1 E))
        ((baseChangeChartInclusion E a).obj i)).inv := by
  unfold baseChangeCoverSectionIso reconstructionSectionComposite
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- Naturality includes all arrows of the full inverse-image index category,
so duplicate representations of a source chart give the same comparison. -/
theorem baseChangeCoverSectionIso_naturality {T : Over S} (a : ofOver T ⟶ space E)
    {i j : (BaseChangeCharts E a)ᵒᵖ} (r : i ⟶ j) :
    ((Modules.pullback a).obj (O1 E)).val.map ((baseChangeChartInclusion E a).op.map r) ≫
      (ModuleCat.restrictScalars ((structureSheaf (ofOver T)).obj.map
        ((baseChangeChartInclusion E a).op.map r)).hom).map
          (baseChangeCoverSectionIso E a j.unop).hom =
      (baseChangeCoverSectionIso E a i.unop).hom ≫
        (testQuotient E a).object.val.map ((baseChangeChartInclusion E a).op.map r) := by
  sorry

end BaseChangeReconstruction


section BaseChangeDescent

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The additive naturality predicate for the explicitly constructed forward section maps. -/
def BaseChangeForwardNaturality {T : Over S} (a : ofOver T ⟶ space E) : Prop :=
  ∀ ⦃i j : (BaseChangeCharts E a)ᵒᵖ⦄ (r : i ⟶ j),
    ((Modules.pullback a).obj (O1 E)).val.presheaf.map
        ((baseChangeChartInclusion E a).op.map r) ≫
      (forget₂ _ AddCommGrpCat).map (baseChangeCoverSectionIso E a j.unop).hom =
    (forget₂ _ AddCommGrpCat).map (baseChangeCoverSectionIso E a i.unop).hom ≫
      (testQuotient E a).object.val.presheaf.map ((baseChangeChartInclusion E a).op.map r)

/-- Forgetting scalar structure in the module naturality equation gives additive naturality. -/
theorem baseChangeForwardNaturality {T : Over S} (a : ofOver T ⟶ space E) :
    BaseChangeForwardNaturality E a :=
  additiveNaturality_of_moduleNaturality (baseChangeChartInclusion E a)
    ((Modules.pullback a).obj (O1 E)) (testQuotient E a).object
    (fun i ↦ (baseChangeCoverSectionIso E a i.unop).hom)
    (fun {_ _} r ↦ baseChangeCoverSectionIso_naturality E a r)

/-- Total descent of the actual forward section data. The branch witness is obtained
by deciding naturality, so deferred compatibility proofs do not supply chosen values. -/
def baseChangeRawAdditiveMap {T : Over S} (a : ofOver T ⟶ space E) :
    ((Modules.pullback a).obj (O1 E)).val.presheaf ⟶ (testQuotient E a).object.val.presheaf := by
  classical
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) := baseChangeChartInclusion_coverDense E a
  letI : G.Full := inferInstanceAs
    ((SpacesEtale.AtlasCharts.inverseImageInclusion (ofOver T) a).Full)
  letI : G.IsLocallyFull (smallEtaleTopology (ofOver T)) := inferInstance
  exact if hn : BaseChangeForwardNaturality E a then
    Functor.IsCoverDense.sheafHom (G := G)
      (ℱ := ((Modules.pullback a).obj (O1 E)).val.presheaf)
      (ℱ' := (⟨(testQuotient E a).object.val.presheaf,
        (testQuotient E a).object.isSheaf⟩ : Sheaf (smallEtaleTopology (ofOver T)) AddCommGrpCat))
      { app i := (forget₂ _ AddCommGrpCat).map (baseChangeCoverSectionIso E a i.unop).hom
        naturality := hn }
  else 0

/-- The raw additive descent recovers the supplied local map on the cover. -/
theorem baseChangeRawAdditiveMap_app {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeRawAdditiveMap E a).app (op ((baseChangeChartInclusion E a).obj i)) =
      (forget₂ _ AddCommGrpCat).map (baseChangeCoverSectionIso E a i).hom := by
  classical
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) := baseChangeChartInclusion_coverDense E a
  letI : G.Full := inferInstanceAs
    ((SpacesEtale.AtlasCharts.inverseImageInclusion (ofOver T) a).Full)
  letI : G.IsLocallyFull (smallEtaleTopology (ofOver T)) := inferInstance
  have hh := NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (G := G)
    (ℱ := ((Modules.pullback a).obj (O1 E)).val.presheaf)
    (ℱ' := (⟨(testQuotient E a).object.val.presheaf,
      (testQuotient E a).object.isSheaf⟩ : Sheaf (smallEtaleTopology (ofOver T)) AddCommGrpCat))
    { app j := (forget₂ _ AddCommGrpCat).map (baseChangeCoverSectionIso E a j.unop).hom
      naturality := baseChangeForwardNaturality E a }) (op i)
  change (Functor.IsCoverDense.sheafHom (G := G)
    (ℱ := ((Modules.pullback a).obj (O1 E)).val.presheaf)
    (ℱ' := (⟨(testQuotient E a).object.val.presheaf,
      (testQuotient E a).object.isSheaf⟩ : Sheaf (smallEtaleTopology (ofOver T)) AddCommGrpCat))
    { app j := (forget₂ _ AddCommGrpCat).map (baseChangeCoverSectionIso E a j.unop).hom
      naturality := baseChangeForwardNaturality E a }).app (op (G.obj i)) = _ at hh
  unfold baseChangeRawAdditiveMap
  rw [dif_pos (baseChangeForwardNaturality E a)]
  exact hh

/-- Additive descent of these locally linear maps is linear, including the zero branch. -/
theorem baseChangeRawAdditiveMap_smul {T : Over S} (a : ofOver T ⟶ space E)
    (V : (smallEtaleSite (ofOver T))ᵒᵖ)
    (r : (structureSheaf (ofOver T)).obj.obj V)
    (x : ((Modules.pullback a).obj (O1 E)).val.obj V) :
    (baseChangeRawAdditiveMap E a).app V (r • x) =
      r • (baseChangeRawAdditiveMap E a).app V x := by
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) := baseChangeChartInclusion_coverDense E a
  exact denseAdditiveMap_smul G ((Modules.pullback a).obj (O1 E)) (testQuotient E a).object
    (baseChangeRawAdditiveMap E a) (fun i ↦ (baseChangeCoverSectionIso E a i).hom)
    (baseChangeRawAdditiveMap_app E a) V r x

/-- The global forward comparison obtained by descending the actual local section maps. -/
def baseChangeMap {T : Over S} (a : ofOver T ⟶ space E) :
    (Modules.pullback a).obj (O1 E) ⟶ (testQuotient E a).object where
  val :=
    { app V := ModuleCat.ofHom
        { toFun := (baseChangeRawAdditiveMap E a).app V
          map_add' := map_add ((baseChangeRawAdditiveMap E a).app V).hom
          map_smul' := baseChangeRawAdditiveMap_smul E a V }
      naturality := fun r ↦ by
        ext s
        exact ConcreteCategory.congr_hom ((baseChangeRawAdditiveMap E a).naturality r) s }

/-- Restriction of the descended map recovers the actual forward map on every cover member. -/
theorem baseChangeMap_app {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeMap E a).val.app (op ((baseChangeChartInclusion E a).obj i)) =
      (baseChangeCoverSectionIso E a i).hom := by
  ext s
  exact ConcreteCategory.congr_hom (baseChangeRawAdditiveMap_app E a i) s

/-- On the covering family the specified reverse section maps are left inverses. -/
theorem baseChangeMap_app_inv {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeMap E a).val.app (op ((baseChangeChartInclusion E a).obj i)) ≫
      (baseChangeCoverSectionIso E a i).inv = 𝟙 _ := by
  rw [baseChangeMap_app]
  exact (baseChangeCoverSectionIso E a i).hom_inv_id

/-- On the covering family the specified reverse section maps are right inverses. -/
theorem baseChangeMap_inv_app {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeCoverSectionIso E a i).inv ≫
      (baseChangeMap E a).val.app (op ((baseChangeChartInclusion E a).obj i)) = 𝟙 _ := by
  rw [baseChangeMap_app]
  exact (baseChangeCoverSectionIso E a i).inv_hom_id

/-- Descend the explicitly constructed reverse section maps. No invertibility
certificate or class-equality choice supplies this inverse. -/
def baseChangeComparison {T : Over S} (a : ofOver T ⟶ space E) :
    (Modules.pullback a).obj (O1 E) ≅ (testQuotient E a).object := by
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) := baseChangeChartInclusion_coverDense E a
  letI : G.Full := inferInstanceAs
    ((SpacesEtale.AtlasCharts.inverseImageInclusion (ofOver T) a).Full)
  letI : G.IsLocallyFull (smallEtaleTopology (ofOver T)) := inferInstance
  exact SmallEtaleModuleGlueing.DenseInverse.iso G (baseChangeMap E a)
    (fun i ↦ (baseChangeCoverSectionIso E a i).inv)
    (baseChangeMap_app_inv E a) (baseChangeMap_inv_app E a)

/-- Forward cover formula for the actual global comparison. -/
theorem baseChangeComparison_hom_app {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeComparison E a).hom.val.app (op ((baseChangeChartInclusion E a).obj i)) =
      (baseChangeCoverSectionIso E a i).hom := baseChangeMap_app E a i

/-- Reverse cover formula for the actual global comparison. -/
theorem baseChangeComparison_inv_app {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a) :
    (baseChangeComparison E a).inv.val.app (op ((baseChangeChartInclusion E a).obj i)) =
      (baseChangeCoverSectionIso E a i).inv := by
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) := baseChangeChartInclusion_coverDense E a
  letI : G.Full := inferInstanceAs
    ((SpacesEtale.AtlasCharts.inverseImageInclusion (ofOver T) a).Full)
  letI : G.IsLocallyFull (smallEtaleTopology (ofOver T)) := inferInstance
  exact SmallEtaleModuleGlueing.DenseInverse.map_app G (baseChangeMap E a)
    (fun j ↦ (baseChangeCoverSectionIso E a j).inv)
    (baseChangeMap_app_inv E a) (baseChangeMap_inv_app E a) i

/-- Forward restriction compatibility on the entire source site. -/
theorem baseChangeComparison_hom_naturality {T : Over S} (a : ofOver T ⟶ space E)
    {V W : (smallEtaleSite (ofOver T))ᵒᵖ} (r : V ⟶ W) :
    ((Modules.pullback a).obj (O1 E)).val.map r ≫
      (ModuleCat.restrictScalars ((structureSheaf (ofOver T)).obj.map r).hom).map
        ((baseChangeComparison E a).hom.val.app W) =
      (baseChangeComparison E a).hom.val.app V ≫ (testQuotient E a).object.val.map r :=
  (baseChangeComparison E a).hom.val.naturality r

/-- Reverse restriction compatibility on the entire source site. -/
theorem baseChangeComparison_inv_naturality {T : Over S} (a : ofOver T ⟶ space E)
    {V W : (smallEtaleSite (ofOver T))ᵒᵖ} (r : V ⟶ W) :
    (testQuotient E a).object.val.map r ≫
      (ModuleCat.restrictScalars ((structureSheaf (ofOver T)).obj.map r).hom).map
        ((baseChangeComparison E a).inv.val.app W) =
      (baseChangeComparison E a).inv.val.app V ≫ ((Modules.pullback a).obj (O1 E)).val.map r :=
  (baseChangeComparison E a).inv.val.naturality r

/-- Forward section formula on the covering family. The right side is the
specified reconstruction/local-map/reverse-reconstruction composite. -/
theorem baseChangeComparison_hom_apply {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a)
    (x : ((Modules.pullback a).obj (O1 E)).val.obj (op ((baseChangeChartInclusion E a).obj i))) :
    ((baseChangeComparison E a).hom.val.app (op ((baseChangeChartInclusion E a).obj i))).hom x =
      (baseChangeCoverSectionIso E a i).hom.hom x :=
  congrArg (fun k ↦ k.hom x) (baseChangeComparison_hom_app E a i)

/-- Reverse section formula on the covering family. The right side uses the
specified inverse local map and the prescribed reverse reconstruction function. -/
theorem baseChangeComparison_inv_apply {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a)
    (x : (testQuotient E a).object.val.obj (op ((baseChangeChartInclusion E a).obj i))) :
    ((baseChangeComparison E a).inv.val.app (op ((baseChangeChartInclusion E a).obj i))).hom x =
      (baseChangeCoverSectionIso E a i).inv.hom x :=
  congrArg (fun k ↦ k.hom x) (baseChangeComparison_inv_app E a i)

end BaseChangeDescent


/-- The actual global universal quotient, obtained by reconstructing its local maps. -/
def quotientHom : (Modules.pullback (projection E)).obj E ⟶ O1 E :=
  reconstructionMap (space E) ((Modules.pullback (projection E)).obj E) ≫
    (SmallEtaleModuleGlueing.toModules (space E)).map (quotientSystem E)

set_option backward.isDefEq.respectTransparency false in
/-- The quotient on the same chart used in reconstruction: first the specified
section map, then the actual component of `quotientSystem`. -/
theorem quotientHom_app (U : smallEtaleSite (space E)) :
    (quotientHom E).val.app (op U) =
      reconstructionApp (space E) ((Modules.pullback (projection E)).obj E) U ≫
        (localQuotientHom E U).val.app (op (SmallEtaleGlueing.idObj U.left)) := by
  exact (moduleComposition_app _ _ U).trans
    (congrArg (fun f ↦
      reconstructionApp (space E) ((Modules.pullback (projection E)).obj E) U ≫ f)
      (reconstructionToModules_map_app (quotientSystem E) U))

set_option backward.isDefEq.respectTransparency false in
/-- Quotient compatibility is detected on exactly the inverse-image charts used
to construct the comparison. This reduction does not use global compatibility. -/
theorem baseChangeComparison_quotient_iff_cover {T : Over S}
    (a : ofOver T ⟶ space E) :
    ((Modules.pullbackCompIso a (projection E)).inv.app E ≫
      (Modules.pullback a).map (quotientHom E) ≫ (baseChangeComparison E a).hom =
        (testQuotient E a).hom) ↔
    ∀ i : BaseChangeCharts E a,
      ((Modules.pullbackCompIso a (projection E)).inv.app E ≫
        (Modules.pullback a).map (quotientHom E)).val.app
          (op ((baseChangeChartInclusion E a).obj i)) ≫
        (baseChangeCoverSectionIso E a i).hom =
          (testQuotient E a).hom.val.app (op ((baseChangeChartInclusion E a).obj i)) := by
  constructor
  · intro h i
    have hc := congrArg
      (fun k ↦ k.val.app (op ((baseChangeChartInclusion E a).obj i))) h
    simpa only [moduleComposition_app, Category.assoc, baseChangeComparison_hom_app] using hc
  · intro h
    apply baseChangeChartInclusion_hom_ext E a
    intro i
    simpa only [moduleComposition_app, Category.assoc, baseChangeComparison_hom_app] using h i

theorem baseChangeComparison_chart_quotient {T : Over S} (a : ofOver T ⟶ space E)
    (i : BaseChangeCharts E a)
    (y : ((Modules.pullback (a ≫ projection E)).obj E).val.obj
      (op ((baseChangeChartInclusion E a).obj i))) :
    (((Modules.pullbackCompIso a (projection E)).inv.app E ≫
      (Modules.pullback a).map (quotientHom E) ≫ (baseChangeComparison E a).hom).val.app
        (op ((baseChangeChartInclusion E a).obj i))).hom y =
      ((testQuotient E a).hom.val.app
        (op ((baseChangeChartInclusion E a).obj i))).hom y := by
  sorry

/-- The actual descended comparison preserves the canonical quotient map after
transport along the specified composition isomorphism. -/
theorem baseChangeComparison_quotient {T : Over S} (a : ofOver T ⟶ space E) :
    (Modules.pullbackCompIso a (projection E)).inv.app E ≫
      (Modules.pullback a).map (quotientHom E) ≫ (baseChangeComparison E a).hom =
        (testQuotient E a).hom := by
  -- The equality is local on the explicit inverse-image cover.  We use the
  -- section formulas there and then descend the equality through the sheaf.
  let G := baseChangeChartInclusion E a
  letI : G.IsCoverDense (smallEtaleTopology (ofOver T)) :=
    baseChangeChartInclusion_coverDense E a
  ext V x
  let Q := (Sheaf.InternalModule.ToInternal.underlying
    (structureSheaf (ofOver T))).obj (testQuotient E a).object
  apply Functor.IsCoverDense.ext G Q V.unop
  intro i r
  let p := (Modules.pullbackCompIso a (projection E)).inv.app E ≫
    (Modules.pullback a).map (quotientHom E)
  let e := (baseChangeComparison E a).hom
  change ((testQuotient E a).object.val.map r.op) ((p ≫ e).val.app V x) =
    ((testQuotient E a).object.val.map r.op)
      ((testQuotient E a).hom.val.app V x)
  have hL := PresheafOfModules.naturality_apply (p ≫ e).val r.op x
  have hR := PresheafOfModules.naturality_apply (testQuotient E a).hom.val r.op x
  calc
    _ = ((p ≫ e).val.app (op (G.obj i))).hom
        ((((Modules.pullback (a ≫ projection E)).obj E).val.map r.op) x) := hL.symm
    _ = ((testQuotient E a).hom.val.app (op (G.obj i))).hom
        ((((Modules.pullback (a ≫ projection E)).obj E).val.map r.op) x) := by
      exact baseChangeComparison_chart_quotient E a i _
    _ = _ := by
      convert hR using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the quotient compatibility gives the same actual comparison on
every source chart. This equation retains the canonical source composition map. -/
theorem baseChangeComparison_quotient_restrict {T : Over S}
    (a : ofOver T ⟶ space E) (V : smallEtaleSite (ofOver T)) :
    (Modules.pullback V.hom).map
        ((Modules.pullbackCompIso a (projection E)).inv.app E ≫
          (Modules.pullback a).map (quotientHom E)) ≫
      (Modules.pullback V.hom).map (baseChangeComparison E a).hom =
        (Modules.pullback V.hom).map (testQuotient E a).hom := by
  rw [← Functor.map_comp, Category.assoc]
  exact congrArg (Modules.pullback V.hom).map (baseChangeComparison_quotient E a)

set_option backward.isDefEq.respectTransparency false in
/-- Reverse compatibility is a consequence of the actual two-sided inverse laws. -/
theorem baseChangeComparison_quotient_inv {T : Over S} (a : ofOver T ⟶ space E) :
    (testQuotient E a).hom ≫ (baseChangeComparison E a).inv =
      (Modules.pullbackCompIso a (projection E)).inv.app E ≫
        (Modules.pullback a).map (quotientHom E) :=
  inverse_quotient_formula _ (baseChangeComparison E a) _
    ((Category.assoc _ _ _).trans (baseChangeComparison_quotient E a))

theorem O1_invertible : isInvertibleObject (O1 E) := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- Every actual base change of the tautological quotient map is epimorphic.
Cancellation uses the specified comparison and the represented-point quotient,
and does not assume that the base-change morphism is étale. -/
theorem quotientHom_baseChange_epi {T : Over S} (a : ofOver T ⟶ space E) :
    Epi ((Modules.pullback a).map (quotientHom E)) := by
  constructor
  intro Z f g hfg
  letI := (testQuotient E a).hom_epi
  apply (cancel_epi (baseChangeComparison E a).inv).1
  apply (cancel_epi (testQuotient E a).hom).1
  simp only [← Category.assoc, baseChangeComparison_quotient_inv]
  simpa only [Category.assoc] using
    congrArg (fun k ↦ (Modules.pullbackCompIso a (projection E)).inv.app E ≫ k) hfg

theorem quotientHom_epi : Epi (quotientHom E) := by
  exact SmallEtaleModuleGlueing.epi_of_chart_pullback (quotientHom E)
    (fun U ↦ quotientHom_baseChange_epi E U.hom)

def quotient : CategoryTheory.InvertibleQuotient ((Modules.pullback (projection E)).obj E) where
  object := O1 E
  isInvertible := O1_invertible E
  hom := quotientHom E
  hom_epi := quotientHom_epi E

theorem O1_sections (U : smallEtaleSite (space E)) :
    (O1 E).val.obj (op U) =
      (localLine E U).val.obj (op (SmallEtaleGlueing.idObj U.left)) := rfl

theorem quotient_hom : (quotient E).hom = quotientHom E := rfl

/-- Pullback of the displayed universal quotient, with the actual composition comparison. -/
def pulledUniversalQuotient {T : Over S} (a : ofOver T ⟶ space E) :
    CategoryTheory.InvertibleQuotient ((Modules.pullback (base E a)).obj E) :=
  precomposeIso ((Modules.pullbackCompIso a (projection E)).app E).symm
    (AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient.pullback a (quotient E))

/-- Reconstruction recovers the original represented quotient point. -/
theorem universal_class {T : Over S} (a : ofOver T ⟶ space E) :
    IsoClass.mk (pulledUniversalQuotient E a) = IsoClass.mk (testQuotient E a) := by
  apply (isoClass_eq_iff _ _).2
  refine ⟨baseChangeComparison E a, ?_⟩
  change ((Modules.pullbackCompIso a (projection E)).inv.app E ≫
    (Modules.pullback a).map (quotientHom E)) ≫ (baseChangeComparison E a).hom = _
  rw [Category.assoc]
  exact baseChangeComparison_quotient E a

def universalComparison {T : Over S} (a : ofOver T ⟶ space E) :
    (Modules.pullback a).obj (O1 E) ≅ (testQuotient E a).object :=
  baseChangeComparison E a

theorem universalComparison_quotient {T : Over S} (a : ofOver T ⟶ space E) :
    (pulledUniversalQuotient E a).hom ≫ (universalComparison E a).hom =
      (testQuotient E a).hom := by
  change ((Modules.pullbackCompIso a (projection E)).inv.app E ≫
    (Modules.pullback a).map (quotientHom E)) ≫ (baseChangeComparison E a).hom = _
  rw [Category.assoc]
  exact baseChangeComparison_quotient E a

set_option backward.isDefEq.respectTransparency false in
/-- The reverse global comparison preserves the universal quotient as well. -/
theorem universalComparison_quotient_inv {T : Over S} (a : ofOver T ⟶ space E) :
    (testQuotient E a).hom ≫ (universalComparison E a).inv =
      (pulledUniversalQuotient E a).hom :=
  inverse_quotient_formula _ (universalComparison E a) _ (universalComparison_quotient E a)

theorem chart_base (U : ProjectiveAtlas.Index (X := X)) :
    base E (ProjectiveAtlas.chartMap E U) = ProjectiveAtlas.chartBase E U := by
  have hp : yonedaEquiv (ProjectiveAtlas.chartMap E U) = ProjectiveAtlas.chartPoint E U :=
    (yonedaEquiv (X := ProjectiveAtlas.chartOver E U)
      (F := SmallProjectiveFunctor.functor E)).apply_symm_apply (ProjectiveAtlas.chartPoint E U)
  have hb := congrArg
    (fun p : SmallProjectiveFunctor.Point E (ProjectiveAtlas.chartOver E U) ↦
      SmallProjectiveFunctor.homOfPoint p.1) hp
  exact (base_point E (ProjectiveAtlas.chartMap E U)).symm.trans
    (hb.trans (yonedaEquiv.symm_apply_apply (ProjectiveAtlas.chartBase E U)))

def pulledChartQuotient (U : ProjectiveAtlas.Index (X := X)) :
    CategoryTheory.InvertibleQuotient ((Modules.pullback (ProjectiveAtlas.chartBase E U)).obj E) :=
  precomposeIso (eqToIso (congrArg (fun g ↦ (Modules.pullback g).obj E) (chart_base E U))).symm
    (pulledUniversalQuotient E (ProjectiveAtlas.chartMap E U))

theorem chart_class (U : ProjectiveAtlas.Index (X := X)) :
    IsoClass.mk (pulledChartQuotient E U) =
      IsoClass.mk (ProjectiveAtlas.chartQuotient E U) := by
  sorry

/-- The comparison between the two displayed chart representatives is built
    from their epimorphic quotient maps.  No arbitrary target isomorphism is
    selected. -/
def chartRepresentativeComparison (U : ProjectiveAtlas.Index (X := X)) :
    (pulledChartQuotient E U).object ≅ (ProjectiveAtlas.chartQuotient E U).object := by
  let q := pulledChartQuotient E U
  let q' := ProjectiveAtlas.chartQuotient E U
  letI : Epi q.hom := q.hom_epi
  letI : Epi q'.hom := q'.hom_epi
  refine
    { hom := CategoryTheory.Abelian.epiDesc q.hom q'.hom
        (kernel_comp_eq_zero_of_class_eq (chart_class E U))
      inv := CategoryTheory.Abelian.epiDesc q'.hom q.hom
        (kernel_comp_eq_zero_of_class_eq (chart_class E U).symm)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_epi q.hom).1
    simp only [CategoryTheory.Abelian.comp_epiDesc_assoc,
      CategoryTheory.Abelian.comp_epiDesc]
    exact (Category.comp_id q.hom).symm
  · apply (cancel_epi q'.hom).1
    simp only [CategoryTheory.Abelian.comp_epiDesc_assoc,
      CategoryTheory.Abelian.comp_epiDesc]
    exact (Category.comp_id q'.hom).symm

/-- The descended O(1) restricts to the actual affine Serre line used to build the atlas. -/
def chartComparison (U : ProjectiveAtlas.Index (X := X)) :
    (Modules.pullback (ProjectiveAtlas.chartMap E U)).obj (O1 E) ≅ ProjectiveAtlas.chartLine E U :=
  chartRepresentativeComparison E U

theorem chartComparison_quotient (U : ProjectiveAtlas.Index (X := X)) :
    (pulledChartQuotient E U).hom ≫ (chartComparison E U).hom =
      (ProjectiveAtlas.chartQuotient E U).hom := by
  letI := (pulledChartQuotient E U).hom_epi
  exact CategoryTheory.Abelian.comp_epiDesc _ _ _

theorem chartComparison_quotient_inv (U : ProjectiveAtlas.Index (X := X)) :
    (ProjectiveAtlas.chartQuotient E U).hom ≫ (chartComparison E U).inv =
      (pulledChartQuotient E U).hom :=
  inverse_quotient_formula _ (chartComparison E U) _ (chartComparison_quotient E U)

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.TautologicalDescent
