module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Faithfulness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SmallRelocalization
public import ReasLib.Algebra.Group.Units.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation.Descent
import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.LocalHom
public import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Reconstruction of algebraic-space morphisms from small étale ringed topoi

An objectwise-local morphism of small étale ringed topoi of algebraic spaces over `Spec ℤ`
is `2`-isomorphic to the morphism induced by a unique morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace EtaleReconstruction

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

open CategoryTheory.Sheaf.InternalRing MonoidalCategory CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the scalar sections on a chart preserves the ring operations, since
inverse image preserves finite products and the inverse-image structure map is a ring map. -/
private theorem chartValue_ring_laws
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    chartValue g s 0 = 0 ∧ chartValue g s 1 = 1 ∧
      (∀ r t, chartValue g s (r + t) = chartValue g s r + chartValue g s t) ∧
      (∀ r t, chartValue g s (r * t) = chartValue g s r * chartValue g s t) := by
  let F := g.toTopos.inverseImage
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  let K := smallEtaleTopology X
  let J := smallEtaleTopology Y
  let O := structureSheaf Y
  let P : Sheaf J (Type u) := EtaleRingedTopos.structureTypes Y
  let I := (g.toTopos.ringInverseImage.obj O).obj.obj (op U)
  let σ : I →+* (structureSheaf X).obj.obj (op U) := (g.structureMap.hom.app (op U)).hom
  let elem (r : Γ(V.left.left, ⊤)) : etaleRepresentable V ⟶ P := J.yonedaEquiv.symm r
  let pull (r : Γ(V.left.left, ⊤)) : I := K.yonedaEquiv (s ≫ F.map (elem r))
  have eval (r) : chartValue g s r = σ (pull r) := by
    unfold chartValue pull σ
    simp only [RingedSite.ToposHom.underlyingMap, ← Category.assoc,
      GrothendieckTopology.yonedaEquiv_comp, MorphismOfTopoiIn.ringInverseImageForgetIso,
      MorphismOfTopoiIn.internalRingInverseImageForgetIso, Functor.mapRingOfFiniteProductsForgetIso,
      fromInternalForgetIso, toInternalForgetIso]
    simp
    rfl
  have unit (m : 𝟙_ (Sheaf J (Type u)) ⟶ P) :
      s ≫ F.map (toUnit _ ≫ m) = toUnit _ ≫ Functor.LaxMonoidal.ε F ≫ F.map m := by
    rw [Functor.map_comp, ← Functor.Monoidal.toUnit_ε_assoc, ← Category.assoc]
    rw [show s ≫ toUnit _ = toUnit _ from toUnit_unique _ _]
  have binary (k : P ⊗ P ⟶ P) (r t : Γ(V.left.left, ⊤)) :
      s ≫ F.map (lift (elem r) (elem t) ≫ k) =
        lift (s ≫ F.map (elem r)) (s ≫ F.map (elem t)) ≫
          Functor.LaxMonoidal.μ F P P ≫ F.map k := by
    simp only [Functor.map_comp, ← Functor.Monoidal.lift_μ, comp_lift_assoc, Category.assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : elem 0 = toUnit _ ≫ zero O := by
      apply J.yonedaEquiv.injective
      exact J.yonedaEquiv.apply_symm_apply _
    have hp : pull 0 = (0 : I) := by
      change K.yonedaEquiv (s ≫ F.map (elem 0)) = _
      rw [he, unit]
      rfl
    simpa only [eval, hp, map_zero]
  · have he : elem 1 = toUnit _ ≫ one O := by
      apply J.yonedaEquiv.injective
      exact J.yonedaEquiv.apply_symm_apply _
    have hp : pull 1 = (1 : I) := by
      change K.yonedaEquiv (s ≫ F.map (elem 1)) = _
      rw [he, unit]
      rfl
    simpa only [eval, hp, map_one]
  · intro r t
    have he : elem (r + t) = lift (elem r) (elem t) ≫ add O := by
      apply J.yonedaEquiv.injective
      change r + t = J.yonedaEquiv (lift (elem r) (elem t) ≫ add O)
      rfl
    have hp : pull (r + t) = pull r + pull t := by
      change K.yonedaEquiv (s ≫ F.map (elem (r + t))) = _
      rw [he, binary]
      rfl
    simpa only [eval, hp, map_add]
  · intro r t
    have he : elem (r * t) = lift (elem r) (elem t) ≫ mul O := by
      apply J.yonedaEquiv.injective
      change r * t = J.yonedaEquiv (lift (elem r) (elem t) ≫ mul O)
      rfl
    have hp : pull (r * t) = pull r * pull t := by
      change K.yonedaEquiv (s ≫ F.map (elem (r * t))) = _
      rw [he, binary]
      rfl
    simpa only [eval, hp, map_mul]

/-- The ring map on the global sections of two charts associated to a section of
`g⁻¹h_V` on `U`. -/
def chartRingMap (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    Γ(V.left.left, ⊤) ⟶ Γ(U.left.left, ⊤) :=
  CommRingCat.ofHom
    { toFun := chartValue g s
      map_zero' := by exact (chartValue_ring_laws g s).1
      map_one' := by exact (chartValue_ring_laws g s).2.1
      map_add' := by exact (chartValue_ring_laws g s).2.2.1
      map_mul' := by exact (chartValue_ring_laws g s).2.2.2 }

/-- The chart ring map evaluates the given inverse-image parameter on the pulled-back
regular function. In particular its value is fixed before any comparison is inverted. -/
@[simp]
theorem chartRingMap_apply (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (r : Γ(V.left.left, ⊤)) :
    chartRingMap g s r = chartValue g s r := rfl

/-- The local scheme morphism attached to a section of the inverse image of an
affine étale chart of the target. -/
def affineChartHom (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    U.left.left ⟶ V.left.left :=
  U.left.left.toSpecΓ ≫ Spec.map (chartRingMap g s) ≫ V.left.left.isoSpec.inv

/-- The reconstructed chart morphism is a morphism over the terminal base.
The target chart remains affine; `g` and the chart parameter `s` are arbitrary. -/
def affineChartOverHom (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    U.left ⟶ V.left :=
  Over.homMk (affineChartHom g s) (hS.hom_ext _ _)

@[simp]
theorem affineChartOverHom_left (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (affineChartOverHom hS g s).left = affineChartHom g s := rfl

/-- The geometric endpoint on ordinary small étale slices: the actual small étale
morphism of the reconstructed scheme map, conjugated by the specified localization maps. -/
def affineChartConjugate (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    RingedSite.ToposHom ((ringedSite X).localization U) ((ringedSite Y).localization V) :=
  @etaleRelocalizeConjugateScheme S U.left V.left X Y U.hom
    (ofOverMap (affineChartOverHom hS g s)) V.hom U.prop V.prop

set_option backward.isDefEq.respectTransparency false in
/-- Pullback by the reconstructed affine-chart map is the specified ring map. -/
theorem affineChartHom_appTop (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (affineChartHom g s).appTop = chartRingMap g s := by
  have h : affineChartHom g s ≫ V.left.left.toSpecΓ =
      U.left.left.toSpecΓ ≫ Spec.map (chartRingMap g s) := by
    unfold affineChartHom
    simp only [Category.assoc, Scheme.isoSpec_inv_toSpecΓ, Category.comp_id]
  have h' := (Scheme.toSpecΓ_naturality (affineChartHom g s)).symm.trans h
  apply (cancel_epi (Scheme.ΓSpecIso Γ(V.left.left, ⊤)).hom).mp
  simpa only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
    Iso.hom_inv_id_assoc] using congrArg Scheme.Hom.appTop h'

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed scheme maps form a commuting square whenever the two
parameters form the corresponding square on inverse images. -/
theorem affineChartHom_naturality
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : (smallEtaleTopology X).yoneda.map a ≫ s =
      s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b)) :
    a.left.left ≫ affineChartHom g s = affineChartHom g s' ≫ b.left.left := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, affineChartHom_appTop,
    affineChartHom_appTop]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change a.left.left.appTop (chartValue g s r) =
    chartValue g s' (b.left.left.appTop r)
  rw [← chartValue_source g a s, h, chartValue_target]

/-! ### Comparison on affine representable tests

The following presheaves keep the two kinds of test sections separate. The
native sections are fibres of the original inverse-image parameter; the
geometric sections are lifts along the actual reconstructed scheme map.
The map from native to geometric sections is defined before asserting its
invertibility. These are test-level comparisons, not yet an extension to all
sheaves on the target slice.
-/

/-- Native sections over a source slice test, with the prescribed image in `g⁻¹h_V`.
The carrier is the actual section type of `g⁻¹h_W`, in the original universe. -/
def affineTestNativeSections
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U T : smallEtaleSite X} {V W : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (a : T ⟶ U) (b : W ⟶ V) :=
  {t : (g.toTopos.inverseImage.obj (etaleRepresentable W)).obj.obj (op T) //
    (smallEtaleTopology X).yonedaEquiv.symm t ≫
        g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s}

/-- Geometric sections are actual scheme lifts over `affineChartHom g s`. -/
def affineTestGeometricSections
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U T : smallEtaleSite X} {V W : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (a : T ⟶ U) (b : W ⟶ V) :=
  {l : T.left.left ⟶ W.left.left //
    l ≫ b.left.left = a.left.left ≫ affineChartHom g s}

set_option backward.isDefEq.respectTransparency false in
/-- A native test section gives an actual morphism into the native slice
inverse image. Its two projections are the parameter and the source test. -/
def affineTestNativeSliceHom
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U T : smallEtaleSite X} {V W : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (a : T ⟶ U) (b : W ⟶ V) (t : affineTestNativeSections g s a b) :
    Over.mk ((smallEtaleTopology X).yoneda.map a) ⟶
      (localSliceInverseImage g s).obj (Over.mk ((smallEtaleTopology Y).yoneda.map b)) :=
  Over.homMk
    (pullback.lift ((smallEtaleTopology X).yonedaEquiv.symm t.val)
      ((smallEtaleTopology X).yoneda.map a) t.property)
    (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Read a native slice morphism by its first pullback projection. -/
def affineTestNativeOfSliceHom
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U T : smallEtaleSite X} {V W : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (a : T ⟶ U) (b : W ⟶ V)
    (t : Over.mk ((smallEtaleTopology X).yoneda.map a) ⟶
      (localSliceInverseImage g s).obj (Over.mk ((smallEtaleTopology Y).yoneda.map b))) :
    affineTestNativeSections g s a b :=
  ⟨(smallEtaleTopology X).yonedaEquiv
      (t.left ≫ pullback.fst
        (g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b)) s), by
    rw [Equiv.symm_apply_apply, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ s) (Over.w t)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The section fibre is exactly the representable test of the original native
slice inverse image; both directions use the specified pullback projections. -/
def affineTestNativeSliceEquiv
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U T : smallEtaleSite X} {V W : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (a : T ⟶ U) (b : W ⟶ V) :
    affineTestNativeSections g s a b ≃
      (Over.mk ((smallEtaleTopology X).yoneda.map a) ⟶
        (localSliceInverseImage g s).obj (Over.mk ((smallEtaleTopology Y).yoneda.map b))) where
  toFun := affineTestNativeSliceHom g s a b
  invFun := affineTestNativeOfSliceHom g s a b
  left_inv t := by
    apply Subtype.ext
    change (smallEtaleTopology X).yonedaEquiv
      (pullback.lift _ _ _ ≫ pullback.fst _ _) = t.val
    erw [pullback.lift_fst]
    exact (smallEtaleTopology X).yonedaEquiv.apply_symm_apply _
  right_inv t := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = t.left ≫ pullback.fst _ _
      erw [pullback.lift_fst]
      exact (smallEtaleTopology X).yonedaEquiv.symm_apply_apply _
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = t.left ≫ pullback.snd _ _
      erw [pullback.lift_snd]
      exact (Over.w t).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a native test section is restriction in the given inverse image. -/
def affineTestNativePresheaf
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : (Over U)ᵒᵖ ⥤ Type u where
  obj A := affineTestNativeSections g s A.unop.hom b
  map {A B} k := TypeCat.ofHom fun t ↦ ⟨
    (g.toTopos.inverseImage.obj (etaleRepresentable W)).obj.map k.unop.left.op t.val, by
      have he := (smallEtaleTopology X).yonedaEquiv_symm_naturality_left k.unop.left
        (g.toTopos.inverseImage.obj (etaleRepresentable W)) t.val
      calc
        _ = ((smallEtaleTopology X).yoneda.map k.unop.left ≫
            (smallEtaleTopology X).yonedaEquiv.symm t.val) ≫
              g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) :=
          congrArg (fun z ↦ z ≫ g.toTopos.inverseImage.map
            ((smallEtaleTopology Y).yoneda.map b)) he.symm
        _ = (smallEtaleTopology X).yoneda.map k.unop.left ≫
            ((smallEtaleTopology X).yoneda.map A.unop.hom ≫ s) :=
          (Category.assoc _ _ _).trans
            (congrArg (fun z ↦ (smallEtaleTopology X).yoneda.map k.unop.left ≫ z) t.property)
        _ = ((smallEtaleTopology X).yoneda.map k.unop.left ≫
            (smallEtaleTopology X).yoneda.map A.unop.hom) ≫ s :=
          (Category.assoc _ _ _).symm
        _ = (smallEtaleTopology X).yoneda.map (k.unop.left ≫ A.unop.hom) ≫ s :=
          congrArg (fun z ↦ z ≫ s) ((smallEtaleTopology X).yoneda.map_comp _ _).symm
        _ = (smallEtaleTopology X).yoneda.map B.unop.hom ≫ s :=
          congrArg (fun z ↦ (smallEtaleTopology X).yoneda.map z ≫ s) (Over.w k.unop)⟩
  map_id A := by
    ext t
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((g.toTopos.inverseImage.obj (etaleRepresentable W)).obj.map_id (op A.unop.left)) t.val
  map_comp k l := by
    ext t
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((g.toTopos.inverseImage.obj (etaleRepresentable W)).obj.map_comp
        k.unop.left.op l.unop.left.op) t.val

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf of scheme lifts; restriction is precomposition of scheme maps. -/
def affineTestGeometricPresheaf
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V W : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : (Over U)ᵒᵖ ⥤ Type u where
  obj A := affineTestGeometricSections g s A.unop.hom b
  map {A B} k := TypeCat.ofHom fun l ↦ ⟨k.unop.left.left.left ≫ l.val, by
    have ha : k.unop.left.left.left ≫ A.unop.hom.left.left = B.unop.hom.left.left :=
      congrArg (fun z : B.unop.left ⟶ U ↦ z.left.left) (Over.w k.unop)
    calc
      _ = k.unop.left.left.left ≫ (l.val ≫ b.left.left) := Category.assoc _ _ _
      _ = k.unop.left.left.left ≫ (A.unop.hom.left.left ≫ affineChartHom g s) :=
        congrArg (fun z ↦ k.unop.left.left.left ≫ z) l.property
      _ = (k.unop.left.left.left ≫ A.unop.hom.left.left) ≫ affineChartHom g s :=
        (Category.assoc _ _ _).symm
      _ = B.unop.hom.left.left ≫ affineChartHom g s :=
        congrArg (fun z ↦ z ≫ affineChartHom g s) ha⟩
  map_id A := by
    ext l
    apply Subtype.ext
    exact Category.id_comp l.val
  map_comp k l := by
    ext t
    apply Subtype.ext
    exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual comparison on affine tests sends a native parameter to its
Γ–Spec scheme map. The lift equation is precisely chart-map naturality. -/
def affineTestComparisonMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : affineTestNativePresheaf g s b ⟶ affineTestGeometricPresheaf g s b where
  app A := TypeCat.ofHom fun t ↦ ⟨
    affineChartHom g ((smallEtaleTopology X).yonedaEquiv.symm t.val),
    (affineChartHom_naturality g A.unop.hom b s
      ((smallEtaleTopology X).yonedaEquiv.symm t.val) t.property.symm).symm⟩
  naturality A B k := by
    ext t
    apply Subtype.ext
    change affineChartHom g ((smallEtaleTopology X).yonedaEquiv.symm
        ((g.toTopos.inverseImage.obj (etaleRepresentable W)).obj.map k.unop.left.op t.val)) =
      k.unop.left.left.left ≫ affineChartHom g ((smallEtaleTopology X).yonedaEquiv.symm t.val)
    have he := (smallEtaleTopology X).yonedaEquiv_symm_naturality_left k.unop.left
      (g.toTopos.inverseImage.obj (etaleRepresentable W)) t.val
    have h := affineChartHom_naturality g k.unop.left (𝟙 W)
      ((smallEtaleTopology X).yonedaEquiv.symm t.val)
      ((smallEtaleTopology X).yoneda.map k.unop.left ≫
        (smallEtaleTopology X).yonedaEquiv.symm t.val) (by simp)
    exact (congrArg (fun z ↦ affineChartHom g z) he.symm).trans (by simpa using h.symm)

/-- The forward comparison is computed by the prescribed chart ring map. -/
theorem affineTestComparisonMap_appTop
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) (A : (Over U)ᵒᵖ) (t : (affineTestNativePresheaf g s b).obj A) :
    ((affineTestComparisonMap g s b).app A t).val.appTop =
      chartRingMap g ((smallEtaleTopology X).yonedaEquiv.symm t.val) :=
  affineChartHom_appTop g _

/-- Locality makes the specified affine-test comparison invertible. The proof
obligation is étale local lifting and uniqueness: on strictly henselian stalks
the local ring map induces a bijection on étale solutions, and the unique local
lifts glue. This is a property of the already defined Γ–Spec map. -/
theorem affineTestComparisonMap_isIso
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : IsIso (affineTestComparisonMap g s b) := by
  sorry

/-- The geometric-to-native comparison on affine representable tests, defined
as the unique inverse of the specified Γ–Spec comparison (D1). -/
def affineTestComparison
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : affineTestGeometricPresheaf g s b ⟶ affineTestNativePresheaf g s b := by
  letI := affineTestComparisonMap_isIso g h_local s b
  exact inv (affineTestComparisonMap g s b)

/-- The backward comparison recovers a native section from its Γ–Spec lift. -/
theorem affineTestComparisonMap_comparison
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : affineTestComparisonMap g s b ≫ affineTestComparison g h_local s b = 𝟙 _ := by
  letI := affineTestComparisonMap_isIso g h_local s b
  exact IsIso.hom_inv_id _

/-- Reconstructing the backward comparison gives the original geometric lift. -/
theorem affineTestComparison_comparisonMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) : affineTestComparison g h_local s b ≫ affineTestComparisonMap g s b = 𝟙 _ := by
  letI := affineTestComparisonMap_isIso g h_local s b
  exact IsIso.inv_hom_id _

/-- For the backward component, the native chart ring map is pullback along
the input geometric lift, on every regular function of the affine test chart. -/
theorem affineTestComparison_chartRingMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V W : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine W.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (b : W ⟶ V) (A : (Over U)ᵒᵖ) (l : (affineTestGeometricPresheaf g s b).obj A) :
    chartRingMap g ((smallEtaleTopology X).yonedaEquiv.symm
        ((affineTestComparison g h_local s b).app A l).val) = l.val.appTop := by
  have h := congrArg (fun k ↦ k.app A l)
    (affineTestComparison_comparisonMap g h_local s b)
  have hl := congrArg (fun t ↦ t.val.appTop) h
  exact (affineTestComparisonMap_appTop g s b A _).symm.trans hl

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of a native fibre section with a target slice arrow. -/
def affineTestNativeTargetMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {B B' : Over V} (k : B ⟶ B') :
    affineTestNativePresheaf g s B.hom ⟶ affineTestNativePresheaf g s B'.hom where
  app A := TypeCat.ofHom fun t ↦ ⟨
    (g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map k.left)).hom.app
      (op A.unop.left) t.val, by
    rw [← (smallEtaleTopology X).yonedaEquiv_symm_naturality_right]
    rw [Category.assoc, ← g.toTopos.inverseImage.map_comp,
      ← (smallEtaleTopology Y).yoneda.map_comp, Over.w]
    exact t.property⟩
  naturality A A' a := by
    ext t
    apply Subtype.ext
    exact (g.toTopos.inverseImage.map
      ((smallEtaleTopology Y).yoneda.map k.left)).hom.naturality_apply a.unop.left.op t.val

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of scheme lifts with a target slice arrow. -/
def affineTestGeometricTargetMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {B B' : Over V} (k : B ⟶ B') :
    affineTestGeometricPresheaf g s B.hom ⟶ affineTestGeometricPresheaf g s B'.hom where
  app A := TypeCat.ofHom fun l ↦ ⟨l.val ≫ k.left.left.left, by
    rw [Category.assoc]
    change l.val ≫ (k.left ≫ B'.hom).left.left = _
    rw [Over.w]
    exact l.property⟩
  naturality A A' a := by
    ext l
    apply Subtype.ext
    exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The specified Γ–Spec comparison commutes with target slice arrows. -/
theorem affineTestComparisonMap_target
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {B B' : Over V} [IsAffine B.left.left.left] [IsAffine B'.left.left.left]
    (k : B ⟶ B') :
    affineTestNativeTargetMap g s k ≫ affineTestComparisonMap g s B'.hom =
      affineTestComparisonMap g s B.hom ≫ affineTestGeometricTargetMap g s k := by
  ext A t
  apply Subtype.ext
  change affineChartHom g ((smallEtaleTopology X).yonedaEquiv.symm
      ((g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map k.left)).hom.app
        (op A.unop.left) t.val)) =
    affineChartHom g ((smallEtaleTopology X).yonedaEquiv.symm t.val) ≫ k.left.left.left
  rw [← (smallEtaleTopology X).yonedaEquiv_symm_naturality_right]
  have h := affineChartHom_naturality g (𝟙 A.unop.left) k.left
    ((smallEtaleTopology X).yonedaEquiv.symm t.val ≫
      g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map k.left))
    ((smallEtaleTopology X).yonedaEquiv.symm t.val) (by simp)
  simpa using h

/-- Uniqueness of the D1 inverse transports target naturality to the backward map. -/
theorem affineTestComparison_target
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {B B' : Over V} [IsAffine B.left.left.left] [IsAffine B'.left.left.left]
    (k : B ⟶ B') :
    affineTestGeometricTargetMap g s k ≫ affineTestComparison g h_local s B'.hom =
      affineTestComparison g h_local s B.hom ≫ affineTestNativeTargetMap g s k := by
  letI := affineTestComparisonMap_isIso g h_local s B'.hom
  apply (cancel_mono (affineTestComparisonMap g s B'.hom)).mp
  rw [Category.assoc, affineTestComparison_comparisonMap, Category.comp_id,
    Category.assoc, affineTestComparisonMap_target, ← Category.assoc,
    affineTestComparison_comparisonMap, Category.id_comp]

/-! ### Actual inverse images on affine representable slice tests -/

/-- The representable slice tests, presented by the specified slice equivalence.
The object at `B` is canonically the representable sheaf of `B`. -/
def affineTestSliceRepresentable (Z : AlgebraicSpace S) (C : smallEtaleSite Z) :
    Over C ⥤ Sheaf ((smallEtaleTopology Z).over C) (Type u) :=
  Over.post (smallEtaleTopology Z).yoneda ⋙ (etaleSliceEquivalence Z C).inverse

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a represented slice object are slice arrows. Both directions
retain the underlying arrow; there is no selected representative. -/
def affineTestSliceRepresentableSections (Z : AlgebraicSpace S) (C : smallEtaleSite Z)
    (A B : Over C) :
    ((affineTestSliceRepresentable Z C).obj B).obj.obj (op A) ≃ (A ⟶ B) where
  toFun t := Over.homMk t.val (by exact t.property.app)
  invFun k := ⟨k.left, ⟨by exact Over.w k⟩⟩
  left_inv t := by apply Subtype.ext; rfl
  right_inv k := by apply Over.OverMorphism.ext; rfl

/-- Evaluate a morphism of sheaf slices on the tautological section of a test. -/
def affineTestSliceHomSection (Z : AlgebraicSpace S) (C : smallEtaleSite Z)
    (A : Over C) (H : Over (etaleRepresentable C))
    (t : (Over.post (smallEtaleTopology Z).yoneda).obj A ⟶ H) :
    ((etaleSliceEquivalence Z C).inverse.obj H).obj.obj (op A) :=
  ((etaleSliceEquivalence Z C).inverse.map t).hom.app (op A)
    ((affineTestSliceRepresentableSections Z C A A).symm (𝟙 A))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the tautological section commutes with a source slice arrow. -/
theorem affineTestSliceHomSection_naturality (Z : AlgebraicSpace S)
    (C : smallEtaleSite Z) {A A' : Over C} (k : A' ⟶ A)
    (H : Over (etaleRepresentable C))
    (t : (Over.post (smallEtaleTopology Z).yoneda).obj A ⟶ H) :
    affineTestSliceHomSection Z C A' H
        ((Over.post (smallEtaleTopology Z).yoneda).map k ≫ t) =
      ((etaleSliceEquivalence Z C).inverse.obj H).obj.map k.op
        (affineTestSliceHomSection Z C A H t) := by
  apply Subtype.ext
  change (smallEtaleTopology Z).yonedaEquiv
      ((smallEtaleTopology Z).yoneda.map k.left ≫ t.left) =
    H.left.obj.map k.left.op ((smallEtaleTopology Z).yonedaEquiv t.left)
  exact ((smallEtaleTopology Z).yonedaEquiv_naturality t.left k.left).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a represented slice test to the chart is the represented chart
obtained by the specified inverse localization functor. -/
def affineTestGeometricTargetIso (Z : AlgebraicSpace S) (C : smallEtaleSite Z)
    (B : Over C) :
    (etaleLocalizationIso_hom_toToposHom C.hom).toTopos.inverseImage.obj
        ((affineTestSliceRepresentable Z C).obj B) ≅
      etaleRepresentable ((etaleLocalizationInverse C.hom).obj B) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun A ↦ Equiv.toIso
      ((affineTestSliceRepresentableSections Z C
        ((etaleLocalizationFunctor C.hom).obj A.unop) B).trans
          ((etaleLocalizationEquivalence C.hom).toAdjunction.homEquiv A.unop B)))
    (by
      intro A A' k
      ext t
      exact (etaleLocalizationEquivalence C.hom).toAdjunction.homEquiv_naturality_left
        k.unop ((affineTestSliceRepresentableSections Z C
          ((etaleLocalizationFunctor C.hom).obj A.unop) B) t)))

set_option backward.isDefEq.respectTransparency false in
/-- The represented target identification respects all target slice arrows. -/
theorem affineTestGeometricTargetIso_target (Z : AlgebraicSpace S)
    (C : smallEtaleSite Z) {B B' : Over C} (k : B ⟶ B') :
    (etaleLocalizationIso_hom_toToposHom C.hom).toTopos.inverseImage.map
        ((affineTestSliceRepresentable Z C).map k) ≫
      (affineTestGeometricTargetIso Z C B').hom =
    (affineTestGeometricTargetIso Z C B).hom ≫
      (smallEtaleTopology (ofOver C.left)).yoneda.map
        ((etaleLocalizationInverse C.hom).map k) := by
  ext A t
  change (etaleLocalizationEquivalence C.hom).toAdjunction.homEquiv A.unop B'
      ((affineTestSliceRepresentableSections Z C
        ((etaleLocalizationFunctor C.hom).obj A.unop) B) t ≫ k) = _
  exact (etaleLocalizationEquivalence C.hom).toAdjunction.homEquiv_naturality_right _ _

/-- On the represented target tests, the actual native inverse image is the
specified pullback, returned to the ordinary slice by the same equivalence. -/
def affineTestNativeActualIso
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) :
    (localOrdinaryRingedHom g s).toTopos.inverseImage.obj
        ((affineTestSliceRepresentable Y V).obj B) ≅
      (etaleSliceEquivalence X U).inverse.obj
        ((localSliceInverseImage g s).obj
          ((Over.post (smallEtaleTopology Y).yoneda).obj B)) :=
  (etaleSliceEquivalence X U).unitIso.app _ ≪≫
    (etaleSliceEquivalence X U).inverse.mapIso
      ((localOrdinaryRingedHom_inverseImageIso g s).app _) ≪≫
    (etaleSliceEquivalence X U).inverse.mapIso
      ((localSliceInverseImage g s).mapIso
        ((etaleSliceEquivalence Y V).counitIso.app _))

set_option backward.isDefEq.respectTransparency false in
/-- The native slice bridge is natural in the represented target test. -/
theorem affineTestNativeActualIso_target
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {B B' : Over V} (k : B ⟶ B') :
    (localOrdinaryRingedHom g s).toTopos.inverseImage.map
        ((affineTestSliceRepresentable Y V).map k) ≫
      (affineTestNativeActualIso g s B').hom =
    (affineTestNativeActualIso g s B).hom ≫
      (etaleSliceEquivalence X U).inverse.map
        ((localSliceInverseImage g s).map ((Over.post (smallEtaleTopology Y).yoneda).map k)) := by
  let E := etaleSliceEquivalence X U
  let D := etaleSliceEquivalence Y V
  let F := (localOrdinaryRingedHom g s).toTopos.inverseImage
  let L := localSliceInverseImage g s
  let P : Over V ⥤ Over (etaleRepresentable V) :=
    Over.post (smallEtaleTopology Y).yoneda
  let R := affineTestSliceRepresentable Y V
  let e : R ⋙ F ≅ P ⋙ L ⋙ E.inverse :=
    Functor.isoWhiskerLeft (R ⋙ F) E.unitIso ≪≫
      Functor.isoWhiskerLeft R
        (Functor.isoWhiskerRight (localOrdinaryRingedHom_inverseImageIso g s) E.inverse) ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerRight (Functor.isoWhiskerLeft P D.counitIso) L) E.inverse
  exact e.hom.naturality k

/-- The actual geometric inverse image of a represented slice test. -/
abbrev affineTestGeometricActual (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) :=
  (affineChartConjugate hS g s).toTopos.inverseImage.obj
    ((affineTestSliceRepresentable Y V).obj B)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric parameter-arrow reading is natural in its source chart. -/
theorem affineTestParameterArrow_source (f : X ⟶ Y)
    {C C' : smallEtaleSite X} (D : smallEtaleSite Y) (k : C' ⟶ C)
    (t : etaleRepresentable C ⟶
      (ringedToposHom f).toTopos.inverseImage.obj (etaleRepresentable D)) :
    parameterArrowEquiv f C' D ((smallEtaleTopology X).yoneda.map k ≫ t) =
      (smallEtaleToSpaces X).map k ≫ parameterArrowEquiv f C D t := by
  unfold parameterArrowEquiv
  dsimp only [Equiv.trans_apply]
  rw [← (smallEtaleTopology X).yonedaEquiv_naturality]
  change shrinkYonedaObjObjEquiv
    ((etaleRepresentablePullbackIso f D).hom.hom.app (op C')
      (((ringedToposHom f).toTopos.inverseImage.obj (etaleRepresentable D)).obj.map k.op
        ((smallEtaleTopology X).yonedaEquiv t))) = _
  let read : (etaleRepresentablePullback f D).obj.obj (op C') →
      ((smallEtaleToSpaces X).obj C' ⟶ (etaleBaseChange f).obj D) :=
    shrinkYonedaObjObjEquiv
  have he := (etaleRepresentablePullbackIso f D).hom.hom.naturality_apply k.op
    ((smallEtaleTopology X).yonedaEquiv t)
  exact (congrArg read he).trans
    (shrinkYonedaObjObjEquiv_obj_map ((smallEtaleToSpaces X).map k).op _)

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda and the explicit representable comparison identify actual sections
with parameters for the scheme inverse image. -/
def affineTestGeometricParameterEquiv (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) :
    (affineTestGeometricActual hS g s B).obj.obj (op A) ≃
      (etaleRepresentable ((etaleLocalizationInverse U.hom).obj A) ⟶
        (ringedToposHom (ofOverMap (affineChartOverHom hS g s))).toTopos.inverseImage.obj
          (etaleRepresentable ((etaleLocalizationInverse V.hom).obj B))) :=
  by
    let F := (ringedToposHom (ofOverMap (affineChartOverHom hS g s))).toTopos.inverseImage
    let C := (etaleLocalizationInverse U.hom).obj A
    let D := (etaleLocalizationInverse V.hom).obj B
    let e : (affineTestGeometricActual hS g s B).obj.obj (op A) ≅
        (F.obj (etaleRepresentable D)).obj.obj (op C) :=
      ((sheafToPresheaf (smallEtaleTopology (ofOver U.left)) (Type u) ⋙
        (evaluation _ _).obj (op C)).mapIso (F.mapIso (affineTestGeometricTargetIso Y V B)))
    exact e.toEquiv.trans
      ((smallEtaleTopology (ofOver U.left)).yonedaEquiv
        (X := C) (F := F.obj (etaleRepresentable D))).symm

/-- Read an actual geometric section as a scheme inverse-image parameter. -/
def affineTestGeometricParameter (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :=
  affineTestGeometricParameterEquiv hS g s A B t

set_option backward.isDefEq.respectTransparency false in
/-- Reading the scheme inverse-image parameter commutes with source restriction. -/
theorem affineTestGeometricParameter_source (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {A A' : Over U} (k : A' ⟶ A) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricParameter hS g s A' B
        ((affineTestGeometricActual hS g s B).obj.map k.op t) =
      (smallEtaleTopology (ofOver U.left)).yoneda.map
          ((etaleLocalizationInverse U.hom).map k) ≫
        affineTestGeometricParameter hS g s A B t := by
  apply (smallEtaleTopology (ofOver U.left)).yonedaEquiv.injective
  change (smallEtaleTopology (ofOver U.left)).yonedaEquiv
      ((smallEtaleTopology (ofOver U.left)).yonedaEquiv.symm _) =
    (smallEtaleTopology (ofOver U.left)).yonedaEquiv
      ((smallEtaleTopology (ofOver U.left)).yoneda.map
        ((etaleLocalizationInverse U.hom).map k) ≫
          (smallEtaleTopology (ofOver U.left)).yonedaEquiv.symm _)
  rw [Equiv.apply_symm_apply,
    ← (smallEtaleTopology (ofOver U.left)).yonedaEquiv_naturality,
    Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom
    (((ringedToposHom (ofOverMap (affineChartOverHom hS g s))).toTopos.inverseImage.map
      (affineTestGeometricTargetIso Y V B).hom).hom.naturality
        ((etaleLocalizationInverse U.hom).map k).op) t

set_option backward.isDefEq.respectTransparency false in
/-- Reading geometric parameters commutes with a target slice arrow. -/
theorem affineTestGeometricParameter_target (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) {B B' : Over V} (k : B ⟶ B')
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricParameter hS g s A B'
        (((affineChartConjugate hS g s).toTopos.inverseImage.map
          ((affineTestSliceRepresentable Y V).map k)).hom.app (op A) t) =
      affineTestGeometricParameter hS g s A B t ≫
        (ringedToposHom (ofOverMap (affineChartOverHom hS g s))).toTopos.inverseImage.map
          ((smallEtaleTopology (ofOver V.left)).yoneda.map
            ((etaleLocalizationInverse V.hom).map k)) := by
  apply (smallEtaleTopology (ofOver U.left)).yonedaEquiv.injective
  change (smallEtaleTopology (ofOver U.left)).yonedaEquiv
      ((smallEtaleTopology (ofOver U.left)).yonedaEquiv.symm _) = _
  rw [Equiv.apply_symm_apply, (smallEtaleTopology (ofOver U.left)).yonedaEquiv_comp]
  change _ = _
  have h := congrArg
    (fun z ↦ ((ringedToposHom (ofOverMap (affineChartOverHom hS g s))).toTopos.inverseImage.map z).hom.app
      (op ((etaleLocalizationInverse U.hom).obj A)) t)
    (affineTestGeometricTargetIso_target Y V k)
  simp only [Functor.map_comp, affineTestGeometricParameter, affineTestGeometricParameterEquiv,
    affineChartConjugate, etaleRelocalizeConjugateScheme,
    etaleLocalizationIso_inv_toToposHom, etaleLocalizationIso_inv_morphismOfTopoi,
    RingedSite.ToposHom.ofDirectImage, LeftExactAdjunction.inverseImage,
    LeftExactFunctor.of, Functor.sheafPushforwardContinuous, Functor.op,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    etaleLocalizationInverse_obj, etaleLocalizationInverseObj_eq] at h ⊢
  convert! h using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying scheme lift read from the actual geometric inverse image.
It is the second projection of the actual fibre-product parameter. -/
def affineTestGeometricLift (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    A.left.left.left ⟶ B.left.left.left :=
  (ofOverPreimage
    ((parameterArrowEquiv (ofOverMap (affineChartOverHom hS g s))
      ((etaleLocalizationInverse U.hom).obj A)
      ((etaleLocalizationInverse V.hom).obj B)
      (affineTestGeometricParameter hS g s A B t)).left ≫
        etaleBaseChangeSnd (ofOverMap (affineChartOverHom hS g s))
          ((etaleLocalizationInverse V.hom).obj B))).left

set_option backward.isDefEq.respectTransparency false in
/-- The two projections of the fibre-product parameter give the required lift triangle. -/
theorem affineTestGeometricLift_comm (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricLift hS g s A B t ≫ B.hom.left.left =
      A.hom.left.left ≫ affineChartHom g s := by
  let f := ofOverMap (affineChartOverHom hS g s)
  let W := (etaleLocalizationInverse V.hom).obj B
  let c := parameterArrowEquiv f ((etaleLocalizationInverse U.hom).obj A) W
    (affineTestGeometricParameter hS g s A B t)
  have hc : c.left ≫ etaleBaseChangeHom f W = ofOverMap A.hom.left := c.w
  have hw : (c.left ≫ etaleBaseChangeSnd f W) ≫ ofOverMap B.hom.left =
      ofOverMap A.hom.left ≫ f := by
    change (c.left ≫ etaleBaseChangeSnd f W) ≫ W.hom = _
    rw [Category.assoc, ← (etaleBaseChange_isPullback f W).w, ← Category.assoc, hc]
  have hm : ofOverPreimage (c.left ≫ etaleBaseChangeSnd f W) ≫ B.hom.left =
      A.hom.left ≫ affineChartOverHom hS g s := by
    apply yoneda.map_injective
    change (ofOverFunctor S).map _ = (ofOverFunctor S).map _
    rw [(ofOverFunctor S).map_comp, (ofOverFunctor S).map_comp]
    change ofOverMap (ofOverPreimage _) ≫ ofOverMap B.hom.left = _
    rw [ofOverMap_preimage]
    exact hw
  exact congrArg (fun k ↦ k.left) hm

/-- Decode an actual geometric inverse-image section as a scheme lift. -/
def affineTestGeometricOfConjugateSection (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricSections g s A.hom B.hom :=
  ⟨affineTestGeometricLift hS g s A B t, affineTestGeometricLift_comm hS g s A B t⟩

set_option backward.isDefEq.respectTransparency false in
/-- Convert the lift triangle to the same triangle of represented algebraic spaces. -/
theorem affineTestGeometricSection_square (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) (l : affineTestGeometricSections g s A.hom B.hom) :
    ofOverMap A.hom.left ≫ ofOverMap (affineChartOverHom hS g s) =
      ofOverMap (Over.homMk l.val (hS.hom_ext _ _)) ≫ ofOverMap B.hom.left := by
  have h : A.hom.left ≫ affineChartOverHom hS g s =
      Over.homMk l.val (hS.hom_ext _ _) ≫ B.hom.left := by
    apply Over.OverMorphism.ext
    exact l.property.symm
  exact ((ofOverFunctor S).map_comp _ _).symm.trans
    ((congrArg (ofOverFunctor S).map h).trans ((ofOverFunctor S).map_comp _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The actual fibre-product arrow attached to a geometric lift, specified by
its two projections. -/
def affineTestGeometricSectionArrow (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) (l : affineTestGeometricSections g s A.hom B.hom) :
    (smallEtaleToSpaces (ofOver U.left)).obj ((etaleLocalizationInverse U.hom).obj A) ⟶
      (etaleBaseChange (ofOverMap (affineChartOverHom hS g s))).obj
        ((etaleLocalizationInverse V.hom).obj B) :=
  MorphismProperty.Over.homMk
    ((etaleBaseChange_isPullback (ofOverMap (affineChartOverHom hS g s))
      ((etaleLocalizationInverse V.hom).obj B)).lift
        (ofOverMap A.hom.left) (ofOverMap (Over.homMk l.val (hS.hom_ext _ _)))
        (affineTestGeometricSection_square hS g s A B l))
    ((etaleBaseChange_isPullback (ofOverMap (affineChartOverHom hS g s))
      ((etaleLocalizationInverse V.hom).obj B)).lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Encode a geometric lift using the actual fibre-product parameter, and then
return along the explicit representable comparison. -/
def affineTestGeometricConjugateSection (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) (l : affineTestGeometricSections g s A.hom B.hom) :
    (affineTestGeometricActual hS g s B).obj.obj (op A) :=
  (affineTestGeometricParameterEquiv hS g s A B).symm
    ((parameterArrowEquiv (ofOverMap (affineChartOverHom hS g s))
      ((etaleLocalizationInverse U.hom).obj A)
      ((etaleLocalizationInverse V.hom).obj B)).symm
        (affineTestGeometricSectionArrow hS g s A B l))

set_option backward.isDefEq.respectTransparency false in
/-- Decoding the explicitly encoded geometric section recovers its lift. -/
theorem affineTestGeometricOfConjugateSection_conjugateSection (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) (l : affineTestGeometricSections g s A.hom B.hom) :
    affineTestGeometricOfConjugateSection hS g s A B
      (affineTestGeometricConjugateSection hS g s A B l) = l := by
  apply Subtype.ext
  change (ofOverPreimage
    ((parameterArrowEquiv _ _ _ (affineTestGeometricParameterEquiv hS g s A B
      ((affineTestGeometricParameterEquiv hS g s A B).symm _))).left ≫ _)).left = l.val
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (ofOverPreimage
    ((etaleBaseChange_isPullback (ofOverMap (affineChartOverHom hS g s))
      ((etaleLocalizationInverse V.hom).obj B)).lift _ _ _ ≫ _)).left = l.val
  rw [IsPullback.lift_snd, ofOverPreimage_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Encoding the decoded lift recovers the original actual inverse-image section. -/
theorem affineTestGeometricConjugateSection_ofConjugateSection (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricConjugateSection hS g s A B
      (affineTestGeometricOfConjugateSection hS g s A B t) = t := by
  apply (affineTestGeometricParameterEquiv hS g s A B).injective
  change (affineTestGeometricParameterEquiv hS g s A B)
    ((affineTestGeometricParameterEquiv hS g s A B).symm _) = _
  rw [Equiv.apply_symm_apply]
  apply (parameterArrowEquiv _ _ _).injective
  rw [Equiv.apply_symm_apply]
  apply MorphismProperty.Over.Hom.ext
  apply (etaleBaseChange_isPullback (ofOverMap (affineChartOverHom hS g s))
    ((etaleLocalizationInverse V.hom).obj B)).hom_ext
  · change (IsPullback.lift _ _ _ _ ≫ _) = _
    rw [IsPullback.lift_fst]
    exact (parameterArrowEquiv _ _ _ (affineTestGeometricParameter hS g s A B t)).w.symm
  · change (IsPullback.lift _ _ _ _ ≫ _) = _
    rw [IsPullback.lift_snd]
    change ofOverMap (Over.homMk
      (ofOverPreimage _).left _) = _
    exact ofOverMap_preimage _

set_option backward.isDefEq.respectTransparency false in
/-- Reading a geometric lift commutes with source restriction. -/
theorem affineTestGeometricOfConjugateSection_naturality (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {A A' : Over U} (k : A' ⟶ A) (B : Over V)
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricOfConjugateSection hS g s A' B
        ((affineTestGeometricActual hS g s B).obj.map k.op t) =
      (affineTestGeometricPresheaf g s B.hom).map k.op
        (affineTestGeometricOfConjugateSection hS g s A B t) := by
  apply Subtype.ext
  change (ofOverPreimage
    ((parameterArrowEquiv _ _ _ (affineTestGeometricParameter hS g s A' B
      ((affineTestGeometricActual hS g s B).obj.map k.op t))).left ≫ _)).left = _
  rw [affineTestGeometricParameter_source, affineTestParameterArrow_source]
  have h : ofOverPreimage
      (((smallEtaleToSpaces (ofOver U.left)).map
          ((etaleLocalizationInverse U.hom).map k) ≫
        parameterArrowEquiv (ofOverMap (affineChartOverHom hS g s))
          ((etaleLocalizationInverse U.hom).obj A)
          ((etaleLocalizationInverse V.hom).obj B)
          (affineTestGeometricParameter hS g s A B t)).left ≫
        etaleBaseChangeSnd (ofOverMap (affineChartOverHom hS g s))
          ((etaleLocalizationInverse V.hom).obj B)) =
      k.left.left ≫ ofOverPreimage
        ((parameterArrowEquiv (ofOverMap (affineChartOverHom hS g s))
          ((etaleLocalizationInverse U.hom).obj A)
          ((etaleLocalizationInverse V.hom).obj B)
          (affineTestGeometricParameter hS g s A B t)).left ≫
        etaleBaseChangeSnd (ofOverMap (affineChartOverHom hS g s))
          ((etaleLocalizationInverse V.hom).obj B)) := by
    apply yoneda.map_injective
    change ofOverMap (ofOverPreimage _) = (ofOverFunctor S).map _
    rw [ofOverMap_preimage, (ofOverFunctor S).map_comp]
    change (ofOverMap k.left.left ≫ _) ≫ _ =
      ofOverMap k.left.left ≫ ofOverMap (ofOverPreimage _)
    rw [ofOverMap_preimage, Category.assoc]
  exact congrArg (fun m ↦ m.left) h

set_option backward.isDefEq.respectTransparency false in
/-- The explicit geometric encoding commutes with restriction on the source slice. -/
theorem affineTestGeometricConjugateSection_naturality (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) {A A' : (Over U)ᵒᵖ} (k : A ⟶ A')
    (l : (affineTestGeometricPresheaf g s B.hom).obj A) :
    affineTestGeometricConjugateSection hS g s A'.unop B
      ((affineTestGeometricPresheaf g s B.hom).map k l) =
    (affineTestGeometricActual hS g s B).obj.map k
      (affineTestGeometricConjugateSection hS g s A.unop B l) := by
  have hi : Function.Injective
      (affineTestGeometricOfConjugateSection hS g s A'.unop B) :=
    Function.LeftInverse.injective
      (affineTestGeometricConjugateSection_ofConjugateSection hS g s A'.unop B)
  apply hi
  rw [affineTestGeometricOfConjugateSection_conjugateSection]
  exact ((affineTestGeometricOfConjugateSection_naturality hS g s k.unop B
    (affineTestGeometricConjugateSection hS g s A.unop B l)).trans
      (congrArg ((affineTestGeometricPresheaf g s B.hom).map k)
        (affineTestGeometricOfConjugateSection_conjugateSection hS g s A.unop B l))).symm

/-- The geometric test presheaf maps into the actual conjugate inverse-image sheaf. -/
def affineTestGeometricConjugateMap (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) :
    affineTestGeometricPresheaf g s B.hom ⟶ (affineTestGeometricActual hS g s B).obj where
  app A := TypeCat.ofHom (affineTestGeometricConjugateSection hS g s A.unop B)
  naturality A A' k := by
    ext l
    exact affineTestGeometricConjugateSection_naturality hS g s B k l

/-- The two explicit reading functions give an isomorphism, with no inverse
selected from a new invertibility assertion. -/
def affineTestGeometricConjugateIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) :
    affineTestGeometricPresheaf g s B.hom ≅ (affineTestGeometricActual hS g s B).obj :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso
    { toFun := affineTestGeometricConjugateSection hS g s A.unop B
      invFun := affineTestGeometricOfConjugateSection hS g s A.unop B
      left_inv := affineTestGeometricOfConjugateSection_conjugateSection hS g s A.unop B
      right_inv := affineTestGeometricConjugateSection_ofConjugateSection hS g s A.unop B })
    (by intro A A' k; exact (affineTestGeometricConjugateMap hS g s B).naturality k)

/-- A native fibre section, transported into the actual native inverse-image sheaf. -/
def affineTestNativeActualSection
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) (t : affineTestNativeSections g s A.hom B.hom) :
    ((localOrdinaryRingedHom g s).toTopos.inverseImage.obj
      ((affineTestSliceRepresentable Y V).obj B)).obj.obj (op A) :=
  (affineTestNativeActualIso g s B).inv.hom.app (op A)
    (affineTestSliceHomSection X U A _ (affineTestNativeSliceHom g s A.hom B.hom t))

set_option backward.isDefEq.respectTransparency false in
/-- Transport of native sections respects source restriction. -/
theorem affineTestNativeActualSection_naturality
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) {A A' : (Over U)ᵒᵖ} (k : A ⟶ A')
    (t : (affineTestNativePresheaf g s B.hom).obj A) :
    affineTestNativeActualSection g s A'.unop B
      ((affineTestNativePresheaf g s B.hom).map k t) =
    ((localOrdinaryRingedHom g s).toTopos.inverseImage.obj
      ((affineTestSliceRepresentable Y V).obj B)).obj.map k
        (affineTestNativeActualSection g s A.unop B t) := by
  have ht : affineTestNativeSliceHom g s A'.unop.hom B.hom
      ((affineTestNativePresheaf g s B.hom).map k t) =
      (Over.post (smallEtaleTopology X).yoneda).map k.unop ≫
        affineTestNativeSliceHom g s A.unop.hom B.hom t := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
        ((smallEtaleTopology X).yoneda.map k.unop.left ≫ pullback.lift _ _ _) ≫ _
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact ((smallEtaleTopology X).yonedaEquiv_symm_naturality_left k.unop.left
        (g.toTopos.inverseImage.obj (etaleRepresentable B.left)) t.val).symm
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ =
        ((smallEtaleTopology X).yoneda.map k.unop.left ≫ pullback.lift _ _ _) ≫ _
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← (smallEtaleTopology X).yoneda.map_comp, Over.w]
  dsimp only [affineTestNativeActualSection]
  rw [ht, affineTestSliceHomSection_naturality]
  exact (affineTestNativeActualIso g s B).inv.hom.naturality_apply k _

set_option backward.isDefEq.respectTransparency false in
/-- The pullback arrow of a native section commutes with target postcomposition. -/
theorem affineTestNativeSliceHom_target
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) {B B' : Over V} (k : B ⟶ B')
    (t : affineTestNativeSections g s A.hom B.hom) :
    affineTestNativeSliceHom g s A.hom B'.hom
        ((affineTestNativeTargetMap g s k).app (op A) t) =
      affineTestNativeSliceHom g s A.hom B.hom t ≫
        (localSliceInverseImage g s).map ((Over.post (smallEtaleTopology Y).yoneda).map k) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
      pullback.lift _ _ _ ≫ (pullback.lift _ _ _ ≫ pullback.fst _ _)
    rw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    exact ((smallEtaleTopology X).yonedaEquiv_symm_naturality_right _ _ _).symm
  · change pullback.lift _ _ _ ≫ pullback.snd _ _ =
      pullback.lift _ _ _ ≫ (pullback.lift _ _ _ ≫ pullback.snd _ _)
    rw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the tautological section respects a target slice morphism. -/
theorem affineTestSliceHomSection_target (Z : AlgebraicSpace S)
    (C : smallEtaleSite Z) (A : Over C)
    {H H' : Over (etaleRepresentable C)}
    (t : (Over.post (smallEtaleTopology Z).yoneda).obj A ⟶ H) (k : H ⟶ H') :
    affineTestSliceHomSection Z C A H' (t ≫ k) =
      ((etaleSliceEquivalence Z C).inverse.map k).hom.app (op A)
        (affineTestSliceHomSection Z C A H t) := by
  simp [affineTestSliceHomSection, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Transporting native sections to the actual inverse image respects the target. -/
theorem affineTestNativeActualSection_target
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) {B B' : Over V} (k : B ⟶ B')
    (t : affineTestNativeSections g s A.hom B.hom) :
    affineTestNativeActualSection g s A B'
        ((affineTestNativeTargetMap g s k).app (op A) t) =
      (((localOrdinaryRingedHom g s).toTopos.inverseImage.map
        ((affineTestSliceRepresentable Y V).map k)).hom.app (op A))
          (affineTestNativeActualSection g s A B t) := by
  dsimp only [affineTestNativeActualSection]
  rw [affineTestNativeSliceHom_target, affineTestSliceHomSection_target]
  have h := affineTestNativeActualIso_target g s k
  have hi :
      (etaleSliceEquivalence X U).inverse.map
          ((localSliceInverseImage g s).map ((Over.post (smallEtaleTopology Y).yoneda).map k)) ≫
        (affineTestNativeActualIso g s B').inv =
      (affineTestNativeActualIso g s B).inv ≫
        (localOrdinaryRingedHom g s).toTopos.inverseImage.map
          ((affineTestSliceRepresentable Y V).map k) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  exact ConcreteCategory.congr_hom (congrArg (fun z ↦ z.hom.app (op A)) hi) _

/-- The specified native test map has the actual native inverse-image sheaf as endpoint. -/
def affineTestNativeActualMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) : affineTestNativePresheaf g s B.hom ⟶
      ((localOrdinaryRingedHom g s).toTopos.inverseImage.obj
        ((affineTestSliceRepresentable Y V).obj B)).obj where
  app A := TypeCat.ofHom (affineTestNativeActualSection g s A.unop B)
  naturality A A' k := by
    ext t
    exact affineTestNativeActualSection_naturality g s B k t

/-- The specified comparison between the two actual inverse-image sheaves,
obtained by decoding, the existing D1 inverse, and the native slice bridge. -/
def affineTestActualRepresentableSliceComponent (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) [IsAffine B.left.left.left] :
    (affineTestGeometricActual hS g s B) ⟶
      (localOrdinaryRingedHom g s).toTopos.inverseImage.obj
        ((affineTestSliceRepresentable Y V).obj B) :=
  ⟨(affineTestGeometricConjugateIso hS g s B).inv ≫
    affineTestComparison g h_local s B.hom ≫ affineTestNativeActualMap g s B⟩

set_option maxHeartbeats 800000 in
/-- The component computes by the existing inverse on lift sections and the
specified native slice bridge. -/
@[simp]
theorem affineTestActualRepresentableSliceComponent_app (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) [IsAffine B.left.left.left]
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    (affineTestActualRepresentableSliceComponent hS g h_local s B).hom.app (op A) t =
      affineTestNativeActualSection g s A B
        ((affineTestComparison g h_local s B.hom).app (op A)
          (affineTestGeometricOfConjugateSection hS g s A B t)) := rfl

/-- The decoded lift determines exactly the chart ring map of the native fibre section. -/
theorem affineTestActualRepresentableSliceComponent_chartRingMap (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) [IsAffine B.left.left.left]
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    chartRingMap g ((smallEtaleTopology X).yonedaEquiv.symm
      ((affineTestComparison g h_local s B.hom).app (op A)
        (affineTestGeometricOfConjugateSection hS g s A B t)).val) =
      (affineTestGeometricOfConjugateSection hS g s A B t).val.appTop :=
  affineTestComparison_chartRingMap g h_local s B.hom (op A) _

/-- Affine objects of the ordinary target slice; arrows are all slice morphisms. -/
def affineTestTargetObjects (V : smallEtaleSite Y) : ObjectProperty (Over V) :=
  fun B ↦ IsAffine B.left.left.left

/-- For a geometric input the reconstructed chart map is the projection of
the actual fibre-product parameter to the target chart. -/
theorem affineChartHom_ringedToposHom (a : X ⟶ Y)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶
      (ringedToposHom a).toTopos.inverseImage.obj (etaleRepresentable V)) :
    affineChartHom (ringedToposHom a) s =
      (ofOverPreimage ((parameterArrowEquiv a U V s).left ≫ etaleBaseChangeSnd a V)).left := by
  apply ext_of_isAffine
  rw [affineChartHom_appTop]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact chartValue_ringedToposHom a s

set_option backward.isDefEq.respectTransparency false in
/-- Decoding an actual geometric section commutes with affine target arrows. -/
theorem affineTestGeometricOfConjugateSection_target (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) {B B' : Over V}
    [IsAffine B.left.left.left] [IsAffine B'.left.left.left] (k : B ⟶ B')
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    affineTestGeometricOfConjugateSection hS g s A B'
        (((affineChartConjugate hS g s).toTopos.inverseImage.map
          ((affineTestSliceRepresentable Y V).map k)).hom.app (op A) t) =
      (affineTestGeometricTargetMap g s k).app (op A)
        (affineTestGeometricOfConjugateSection hS g s A B t) := by
  apply Subtype.ext
  change affineTestGeometricLift hS g s A B' _ =
    affineTestGeometricLift hS g s A B t ≫ k.left.left.left
  letI : IsAffine ((etaleLocalizationInverse V.hom).obj B).left.left :=
    ‹IsAffine B.left.left.left›
  letI : IsAffine ((etaleLocalizationInverse V.hom).obj B').left.left :=
    ‹IsAffine B'.left.left.left›
  unfold affineTestGeometricLift
  rw [← affineChartHom_ringedToposHom, ← affineChartHom_ringedToposHom,
    affineTestGeometricParameter_target]
  have h := affineChartHom_naturality
    (ringedToposHom (ofOverMap (affineChartOverHom hS g s)))
    (𝟙 ((etaleLocalizationInverse U.hom).obj A))
    ((etaleLocalizationInverse V.hom).map k)
    (affineTestGeometricParameter hS g s A B t ≫
      (ringedToposHom (ofOverMap (affineChartOverHom hS g s))).toTopos.inverseImage.map
        ((smallEtaleTopology (ofOver V.left)).yoneda.map
          ((etaleLocalizationInverse V.hom).map k)))
    (affineTestGeometricParameter hS g s A B t) (by simp)
  simpa [etaleLocalizationInverse] using h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual comparison commutes with every arrow of affine represented target tests. -/
theorem affineTestActualRepresentableSliceComponent_naturality (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {B B' : Over V} [IsAffine B.left.left.left] [IsAffine B'.left.left.left] (k : B ⟶ B') :
    (affineChartConjugate hS g s).toTopos.inverseImage.map
        ((affineTestSliceRepresentable Y V).map k) ≫
      affineTestActualRepresentableSliceComponent hS g h_local s B' =
    affineTestActualRepresentableSliceComponent hS g h_local s B ≫
      (localOrdinaryRingedHom g s).toTopos.inverseImage.map
        ((affineTestSliceRepresentable Y V).map k) := by
  ext A t
  change (affineTestActualRepresentableSliceComponent hS g h_local s B').hom.app A
      (((affineChartConjugate hS g s).toTopos.inverseImage.map
        ((affineTestSliceRepresentable Y V).map k)).hom.app A t) = _
  rw [affineTestActualRepresentableSliceComponent_app,
    affineTestGeometricOfConjugateSection_target]
  have hc := congrArg (fun z ↦ z.app A
    (affineTestGeometricOfConjugateSection hS g s A.unop B t))
      (affineTestComparison_target g h_local s k)
  change affineTestNativeActualSection g s A.unop B' _ = _
  rw [show (affineTestComparison g h_local s B'.hom).app A
      ((affineTestGeometricTargetMap g s k).app A
        (affineTestGeometricOfConjugateSection hS g s A.unop B t)) = _ from hc]
  exact affineTestNativeActualSection_target g s A.unop k _

/-- A natural transformation between the two actual inverse-image functors,
restricted to affine representable tests. It is not an extension to arbitrary sheaves. -/
def affineTestActualComparison (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (affineTestTargetObjects V).ι ⋙ affineTestSliceRepresentable Y V ⋙
        (affineChartConjugate hS g s).toTopos.inverseImage ⟶
      (affineTestTargetObjects V).ι ⋙ affineTestSliceRepresentable Y V ⋙
        (localOrdinaryRingedHom g s).toTopos.inverseImage where
  app B := by
    letI : IsAffine B.obj.left.left.left := B.property
    exact affineTestActualRepresentableSliceComponent hS g h_local s B.obj
  naturality B B' k := by
    letI : IsAffine B.obj.left.left.left := B.property
    letI : IsAffine B'.obj.left.left.left := B'.property
    exact affineTestActualRepresentableSliceComponent_naturality hS g h_local s k.hom


/-! ### Extension along the canonical affine presentation

The presentation is used through its explicit descent map: glue the maps on all
affine represented sections, then transpose along the *specified* geometric
adjunction. In particular no preserved-colimit witness supplies a chosen desc.
-/

section AffineComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The represented slice tests agree with ordinary slice Yoneda, by the literal
section-to-slice-arrow equivalence. -/
def affineSliceYonedaIso (Z : AlgebraicSpace S) (V : smallEtaleSite Z) (B : Over V) :
    (affineTestSliceRepresentable Z V).obj B ≅
      ((smallEtaleTopology Z).over V).yoneda.obj B :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents
      (fun A ↦ (affineTestSliceRepresentableSections Z V A.unop B).toIso)
      (by intro A A' k; ext t; rfl))

/-- Affine slice objects cover every slice object (use an affine open cover of
its source scheme). No affineness of the base or of the source chart is required. -/
theorem affineTestTargetObjects_coverDense (Z : AlgebraicSpace S) (V : smallEtaleSite Z) :
    (affineTestTargetObjects V).ι.IsCoverDense ((smallEtaleTopology Z).over V) := by
  constructor
  intro B
  rw [GrothendieckTopology.mem_over_iff]
  apply (smallEtaleTopology Z).superset_covering _
    ((SmallEtale.AtlasCharts.inclusion Z).is_cover_of_isCoverDense (smallEtaleTopology Z) B.left)
  rintro A _ ⟨⟨W, l, m, rfl⟩⟩
  have hW : IsAffine ((SmallEtale.AtlasCharts.inclusion Z).obj W).left.left := by
    change IsAffine (Spec
      (((equivSmallModel (AtlasInput.scheme Z).left.AffineEtale).inverse.obj W).left.unop))
    infer_instance
  let D : (affineTestTargetObjects V).FullSubcategory := ⟨Over.mk (m ≫ B.hom), hW⟩
  let q : D.obj ⟶ B := Over.homMk m
  exact ⟨D.obj, q, l, ⟨⟨D, 𝟙 _, q, by simp⟩⟩, rfl⟩

/-- Explicit descent along the canonical affine presentation of an arbitrary
slice sheaf. The map is sheaf gluing, rather than a selected colimit desc. -/
def affinePresentationDesc (Z : AlgebraicSpace S) (V : smallEtaleSite Z)
    (F H : Sheaf ((smallEtaleTopology Z).over V) (Type u))
    (α : (affineTestTargetObjects V).ι.op ⋙ F.obj ⟶
      (affineTestTargetObjects V).ι.op ⋙ H.obj) : F ⟶ H := by
  letI := affineTestTargetObjects_coverDense Z V
  exact ⟨Functor.IsCoverDense.Types.presheafHom α⟩

/-- On each affine generator descent retains the given section map. -/
theorem affinePresentationDesc_restrict (Z : AlgebraicSpace S) (V : smallEtaleSite Z)
    (F H : Sheaf ((smallEtaleTopology Z).over V) (Type u))
    (α : (affineTestTargetObjects V).ι.op ⋙ F.obj ⟶
      (affineTestTargetObjects V).ι.op ⋙ H.obj)
    (B : (affineTestTargetObjects V).FullSubcategory) (x : F.obj.obj (op B.obj)) :
    (affinePresentationDesc Z V F H α).hom.app (op B.obj) x = α.app (op B) x := by
  letI := affineTestTargetObjects_coverDense Z V
  have h := Functor.IsCoverDense.Types.appHom_restrict α (𝟙 (op B.obj)) x
  change Functor.IsCoverDense.Types.appHom α B.obj x = α.app (op B) x
  change H.obj.map (𝟙 (op B.obj)) (Functor.IsCoverDense.Types.appHom α B.obj x) =
    α.app (op B) (F.obj.map (𝟙 (op B.obj)) x) at h
  exact (H.obj.map_id_apply (op B.obj) _).symm.trans
    (h.trans (congrArg (fun t ↦ α.app (op B) t) (F.obj.map_id_apply (op B.obj) x)))

/-- The affine presentation leg, transposed using the geometric endpoint's
own adjunction. All maps are fixed by the represented comparison and Yoneda. -/
def affineAdjunctSection (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (F : Sheaf ((smallEtaleTopology Y).over V) (Type u))
    (B : (affineTestTargetObjects V).FullSubcategory) (x : F.obj.obj (op B.obj)) :
    ((affineChartConjugate hS g s).toTopos.pushforward.obj
      ((localOrdinaryRingedHom g s).toTopos.inverseImage.obj F)).obj.obj (op B.obj) := by
  letI : IsAffine B.obj.left.left.left := B.property
  exact ((smallEtaleTopology Y).over V).yonedaEquiv
    ((affineSliceYonedaIso Y V B.obj).inv ≫
      ((affineChartConjugate hS g s).toTopos.adjunction.homEquiv _ _)
        (affineTestActualRepresentableSliceComponent hS g h_local s B.obj ≫
          (localOrdinaryRingedHom g s).toTopos.inverseImage.map
            ((affineSliceYonedaIso Y V B.obj).hom ≫
              ((smallEtaleTopology Y).over V).yonedaEquiv.symm x)))

/-- Naturality of the transposed affine presentation legs. -/
theorem affineAdjunctSection_naturality (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (F : Sheaf ((smallEtaleTopology Y).over V) (Type u))
    {B B' : (affineTestTargetObjects V).FullSubcategory} (k : B ⟶ B')
    (x : F.obj.obj (op B'.obj)) :
    affineAdjunctSection hS g h_local s F B (F.obj.map k.hom.op x) =
      ((affineChartConjugate hS g s).toTopos.pushforward.obj
        ((localOrdinaryRingedHom g s).toTopos.inverseImage.obj F)).obj.map k.hom.op
          (affineAdjunctSection hS g h_local s F B' x) := by
  sorry

/-- The affine legs as an actual natural transformation of restricted presheaves. -/
def affineAdjunctPresentation (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (F : Sheaf ((smallEtaleTopology Y).over V) (Type u)) :
    (affineTestTargetObjects V).ι.op ⋙ F.obj ⟶
      (affineTestTargetObjects V).ι.op ⋙
        ((affineChartConjugate hS g s).toTopos.pushforward.obj
          ((localOrdinaryRingedHom g s).toTopos.inverseImage.obj F)).obj where
  app B := TypeCat.ofHom (affineAdjunctSection hS g h_local s F B.unop)
  naturality B B' k := by
    ext x
    exact affineAdjunctSection_naturality hS g h_local s F k.unop x

/-- The specified comparison on an arbitrary target sheaf, using explicit
presentation descent and the inverse of the specified adjunction hom-equivalence. -/
def affineInverseImageComponent (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (F : Sheaf ((smallEtaleTopology Y).over V) (Type u)) :
    (affineChartConjugate hS g s).toTopos.inverseImage.obj F ⟶
      (localOrdinaryRingedHom g s).toTopos.inverseImage.obj F :=
  ((affineChartConjugate hS g s).toTopos.adjunction.homEquiv _ _).symm
    (affinePresentationDesc Y V F _ (affineAdjunctPresentation hS g h_local s F))

/-- The extension is natural in every morphism of target sheaves. -/
theorem affineInverseImageComponent_naturality (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    {F H : Sheaf ((smallEtaleTopology Y).over V) (Type u)} (k : F ⟶ H) :
    (affineChartConjugate hS g s).toTopos.inverseImage.map k ≫
        affineInverseImageComponent hS g h_local s H =
      affineInverseImageComponent hS g h_local s F ≫
        (localOrdinaryRingedHom g s).toTopos.inverseImage.map k := by
  sorry

/-- Full-sheaf comparison, with neither endpoint nor component selected by existence. -/
def affineInverseImageComparison (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (affineChartConjugate hS g s).toTopos.inverseImage ⟶
      (localOrdinaryRingedHom g s).toTopos.inverseImage where
  app F := affineInverseImageComponent hS g h_local s F
  naturality _ _ k := affineInverseImageComponent_naturality hS g h_local s k

/-- Descent recovers the original comparison on each affine represented test. -/
theorem affineInverseImageComparison_representable (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (B : Over V) [IsAffine B.left.left.left] :
    (affineInverseImageComparison hS g h_local s).app
        ((affineTestSliceRepresentable Y V).obj B) =
      affineTestActualRepresentableSliceComponent hS g h_local s B := by
  sorry

/-- D1 obligation: invertibility of this specified map, not existence of an
unspecified comparison. Its unique inverse is the only new inverse data below. -/
theorem affineInverseImageComparison_isIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    IsIso (affineInverseImageComparison hS g h_local s) := by
  sorry

/-- The full inverse-image isomorphism of the two actual endpoints. -/
def affineInverseImageIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (affineChartConjugate hS g s).toTopos.inverseImage ≅
      (localOrdinaryRingedHom g s).toTopos.inverseImage := by
  letI := affineInverseImageComparison_isIso hS g h_local s
  exact asIso (affineInverseImageComparison hS g h_local s)

/-- The endpoint on the right is precisely the transported native inverse image. -/
def affineNativeInverseImageIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :=
  affineInverseImageIso hS g h_local s ≪≫ localOrdinaryRingedHom_nativeInverseImageIso g s

/-- The direct-image mate uses both endpoints' own specified adjunctions.
The direction is native direct image to geometric direct image. -/
def affineDirectImageIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (localOrdinaryRingedHom g s).toTopos.pushforward ≅
      (affineChartConjugate hS g s).toTopos.pushforward :=
  conjugateIsoEquiv (localOrdinaryRingedHom g s).toTopos.adjunction
    (affineChartConjugate hS g s).toTopos.adjunction (affineInverseImageIso hS g h_local s)

/-- Explicit unit/comparison/counit formula for the direct-image mate. -/
theorem affineDirectImageIso_hom_app (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (H : Sheaf ((smallEtaleTopology X).over U) (Type u)) :
    (affineDirectImageIso hS g h_local s).hom.app H =
      (affineChartConjugate hS g s).toTopos.adjunction.unit.app
        ((localOrdinaryRingedHom g s).toTopos.pushforward.obj H) ≫
      (affineChartConjugate hS g s).toTopos.pushforward.map
        ((affineInverseImageIso hS g h_local s).hom.app
          ((localOrdinaryRingedHom g s).toTopos.pushforward.obj H)) ≫
      (affineChartConjugate hS g s).toTopos.pushforward.map
        ((localOrdinaryRingedHom g s).toTopos.adjunction.counit.app H) := by
  change (conjugateEquiv (localOrdinaryRingedHom g s).toTopos.adjunction
    (affineChartConjugate hS g s).toTopos.adjunction
    (affineInverseImageIso hS g h_local s).hom).app H = _
  simpa only [Category.assoc] using
    (conjugateEquiv_apply_app (localOrdinaryRingedHom g s).toTopos.adjunction
      (affineChartConjugate hS g s).toTopos.adjunction
      (affineInverseImageIso hS g h_local s).hom H)

/-- The precise ring-valued structure-map triangle required for the TwoIso. -/
theorem affineDirectImageIso_structureMap (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (localOrdinaryRingedHom g s).directStructureMap ≫
      (MorphismOfTopoiIn.ringDirectImageNatTrans
        (affineDirectImageIso hS g h_local s).hom).app
          ((ringedSite X).localization U).structureSheaf =
      (affineChartConjugate hS g s).directStructureMap := by
  sorry

/-- Actual ringed comparison between the transported native localization and
the morphism induced by `affineChartHom g s`. The endpoints are distinct. -/
def affineRingedTwoIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u} (localOrdinaryRingedHom g s) (affineChartConjugate hS g s) where
  homIso := affineDirectImageIso hS g h_local s
  comm := affineDirectImageIso_structureMap hS g h_local s

/-- Transposing the TwoIso recovers the specified full inverse-image comparison. -/
theorem affineRingedTwoIso_inverseImageIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    (affineRingedTwoIso hS g h_local s).inverseImageIso =
      affineInverseImageIso hS g h_local s :=
  (conjugateIsoEquiv (localOrdinaryRingedHom g s).toTopos.adjunction
    (affineChartConjugate hS g s).toTopos.adjunction).symm_apply_apply _

/-- Section calculation of the full ringed comparison on affine represented tests. -/
theorem affineRingedTwoIso_app (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) [IsAffine B.left.left.left]
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    (((affineRingedTwoIso hS g h_local s).inverseImageIso.hom.app
      ((affineTestSliceRepresentable Y V).obj B)).hom.app (op A)) t =
      affineTestNativeActualSection g s A B
        ((affineTestComparison g h_local s B.hom).app (op A)
          (affineTestGeometricOfConjugateSection hS g s A B t)) := by
  rw [affineRingedTwoIso_inverseImageIso]
  change ((affineInverseImageComparison hS g h_local s).app _).hom.app (op A) t = _
  rw [affineInverseImageComparison_representable]
  exact affineTestActualRepresentableSliceComponent_app hS g h_local s A B t

/-- The full TwoIso section formula, together with its regular-function
calculation. Thus the ring map is exactly `chartRingMap` on the decoded native
fibre, and exactly pullback along the geometric lift. -/
theorem affineRingedTwoIso_chartRingMap (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) [IsAffine B.left.left.left]
    (t : (affineTestGeometricActual hS g s B).obj.obj (op A)) :
    (((affineRingedTwoIso hS g h_local s).inverseImageIso.hom.app
      ((affineTestSliceRepresentable Y V).obj B)).hom.app (op A)) t =
        affineTestNativeActualSection g s A B
          ((affineTestComparison g h_local s B.hom).app (op A)
            (affineTestGeometricOfConjugateSection hS g s A B t)) ∧
      chartRingMap g ((smallEtaleTopology X).yonedaEquiv.symm
        ((affineTestComparison g h_local s B.hom).app (op A)
          (affineTestGeometricOfConjugateSection hS g s A B t)).val) =
        (affineTestGeometricOfConjugateSection hS g s A B t).val.appTop :=
  ⟨affineRingedTwoIso_app hS g h_local s A B t,
    affineTestActualRepresentableSliceComponent_chartRingMap hS g h_local s A B t⟩

/-! ### Parameter restriction and its specified mate -/

/-- The two explicit projections to the native pullback commute. -/
theorem localSliceRestrictionComponent_comm
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s)
    (H : Over (etaleRepresentable V')) :
    pullback.fst (g.toTopos.inverseImage.map H.hom) s' ≫
        g.toTopos.inverseImage.map (H.hom ≫ (smallEtaleTopology Y).yoneda.map b) =
      (pullback.snd (g.toTopos.inverseImage.map H.hom) s' ≫
        (smallEtaleTopology X).yoneda.map a) ≫ s := by
  rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc, h,
    Category.assoc]

/-- The parameter restriction map is the literal pullback lift, followed by
postcomposition with the source restriction. -/
def localSliceRestrictionComponent
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s)
    (H : Over (etaleRepresentable V')) :
    (Over.map ((smallEtaleTopology X).yoneda.map a)).obj
        ((localSliceInverseImage g s').obj H) ⟶
      (localSliceInverseImage g s).obj
        ((Over.map ((smallEtaleTopology Y).yoneda.map b)).obj H) :=
  Over.homMk
    (pullback.lift (pullback.fst (g.toTopos.inverseImage.map H.hom) s')
      (pullback.snd (g.toTopos.inverseImage.map H.hom) s' ≫
        (smallEtaleTopology X).yoneda.map a)
      (localSliceRestrictionComponent_comm g a b s s' h H))
    (by exact pullback.lift_snd _ _ _)

/-- Naturality of the explicit pullback lifts defining restriction. -/
theorem localSliceRestrictionComponent_naturality
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s)
    {H K : Over (etaleRepresentable V')} (k : H ⟶ K) :
    (Over.map ((smallEtaleTopology X).yoneda.map a)).map
        ((localSliceInverseImage g s').map k) ≫
        localSliceRestrictionComponent g a b s s' h K =
      localSliceRestrictionComponent g a b s s' h H ≫
        (localSliceInverseImage g s).map
          ((Over.map ((smallEtaleTopology Y).yoneda.map b)).map k) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp [localSliceRestrictionComponent, localSliceInverseImage,
    LeftExactAdjunction.localization, LeftExactAdjunction.inverseImage, Over.pullback, Over.post, Over.map, Category.assoc]

/-- The `Over.map` square, constructed independently of any geometric comparison. -/
def localSliceRestrictionMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    localSliceInverseImage g s' ⋙ Over.map ((smallEtaleTopology X).yoneda.map a) ⟶
      Over.map ((smallEtaleTopology Y).yoneda.map b) ⋙ localSliceInverseImage g s where
  app H := localSliceRestrictionComponent g a b s s' h H
  naturality _ _ k := localSliceRestrictionComponent_naturality g a b s s' h k

/-- The mate is taken under exactly `Over.mapPullbackAdj b` and
`Over.mapPullbackAdj a`, not under an unspecified adjunction. -/
def localSliceRestrictionMate
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    Over.pullback ((smallEtaleTopology Y).yoneda.map b) ⋙ localSliceInverseImage g s' ⟶
      localSliceInverseImage g s ⋙ Over.pullback ((smallEtaleTopology X).yoneda.map a) :=
  ((mateEquiv (Over.mapPullbackAdj ((smallEtaleTopology Y).yoneda.map b))
      (Over.mapPullbackAdj ((smallEtaleTopology X).yoneda.map a)))
        (TwoSquare.mk _ _ _ _ (localSliceRestrictionMap g a b s s' h))).natTrans

/-- The mate of the explicit `Over.map` square is the existing pullback
base-change isomorphism, with its specified direction. -/
theorem localSliceRestrictionMate_eq
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    localSliceRestrictionMate g a b s s' h =
      (localSliceRestrictionIso g a b s s' h).hom := by
  sorry

/-- Unit/counit formula for this mate, at every target slice sheaf. -/
theorem localSliceRestrictionMate_app
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s)
    (H : Over (etaleRepresentable V)) :
    (localSliceRestrictionMate g a b s s' h).app H =
      (Over.mapPullbackAdj ((smallEtaleTopology X).yoneda.map a)).unit.app
        ((localSliceInverseImage g s').obj
          ((Over.pullback ((smallEtaleTopology Y).yoneda.map b)).obj H)) ≫
      (Over.pullback ((smallEtaleTopology X).yoneda.map a)).map
        ((localSliceRestrictionMap g a b s s' h).app
          ((Over.pullback ((smallEtaleTopology Y).yoneda.map b)).obj H)) ≫
      (Over.pullback ((smallEtaleTopology X).yoneda.map a)).map
        ((localSliceInverseImage g s).map
          ((Over.mapPullbackAdj ((smallEtaleTopology Y).yoneda.map b)).counit.app H)) := by
  dsimp [localSliceRestrictionMate, mateEquiv]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

/-! ### Full comparison pasting on parameter restrictions -/

/-- The actual geometric inverse image, presented on slices of sheaves. -/
def affineGeometricSliceInverseImage (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    Over (etaleRepresentable V) ⥤ Over (etaleRepresentable U) :=
  (etaleSliceEquivalence Y V).inverse ⋙
    (affineChartConjugate hS g s).toTopos.inverseImage ⋙
      (etaleSliceEquivalence X U).functor

/-- Transport the full TwoIso's inverse-image comparison through the specified
ordinary-slice equivalences and the native presentation bridge. -/
def affineSliceInverseImageIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V)) :
    affineGeometricSliceInverseImage hS g s ≅ localSliceInverseImage g s :=
  Functor.isoWhiskerLeft (etaleSliceEquivalence Y V).inverse
    (Functor.isoWhiskerRight (affineRingedTwoIso hS g h_local s).inverseImageIso
        (etaleSliceEquivalence X U).functor ≪≫ localOrdinaryRingedHom_inverseImageIso g s) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleSliceEquivalence Y V).counitIso (localSliceInverseImage g s) ≪≫
    Functor.leftUnitor _

/-- Restriction between the actual geometric inverse images, obtained by
transporting the explicit native pullback lift through both full comparisons.
The represented-section formula below identifies its geometric effect. -/
def affineSliceRestrictionMap (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    affineGeometricSliceInverseImage hS g s' ⋙ Over.map ((smallEtaleTopology X).yoneda.map a) ⟶
      Over.map ((smallEtaleTopology Y).yoneda.map b) ⋙ affineGeometricSliceInverseImage hS g s :=
  Functor.whiskerRight (affineSliceInverseImageIso hS g h_local s').hom
      (Over.map ((smallEtaleTopology X).yoneda.map a)) ≫
    localSliceRestrictionMap g a b s s' h ≫
      Functor.whiskerLeft (Over.map ((smallEtaleTopology Y).yoneda.map b))
        (affineSliceInverseImageIso hS g h_local s).inv

/-- Full `Over.map` pasting, retaining the comparison at *both* parameters. -/
theorem affineSliceRestrictionMap_pasting (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    affineSliceRestrictionMap hS g h_local a b s s' h ≫
        Functor.whiskerLeft (Over.map ((smallEtaleTopology Y).yoneda.map b))
          (affineSliceInverseImageIso hS g h_local s).hom =
      Functor.whiskerRight (affineSliceInverseImageIso hS g h_local s').hom
        (Over.map ((smallEtaleTopology X).yoneda.map a)) ≫
          localSliceRestrictionMap g a b s s' h := by
  simp only [affineSliceRestrictionMap, Category.assoc, ← Functor.whiskerLeft_comp,
    Iso.inv_hom_id, Functor.whiskerLeft_id', Category.comp_id]

/-- The pullback restriction iso is transported through both full comparisons,
using exactly the existing native `localSliceRestrictionIso`. -/
def affineSliceRestrictionIso (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    Over.pullback ((smallEtaleTopology Y).yoneda.map b) ⋙
        affineGeometricSliceInverseImage hS g s' ≅
      affineGeometricSliceInverseImage hS g s ⋙
        Over.pullback ((smallEtaleTopology X).yoneda.map a) :=
  Functor.isoWhiskerLeft (Over.pullback ((smallEtaleTopology Y).yoneda.map b))
      (affineSliceInverseImageIso hS g h_local s') ≪≫
    localSliceRestrictionIso g a b s s' h ≪≫
      Functor.isoWhiskerRight (affineSliceInverseImageIso hS g h_local s).symm
        (Over.pullback ((smallEtaleTopology X).yoneda.map a))

/-- Full pullback pasting: this is an equality of natural transformations on
all target slice sheaves, not just a commuting square of scheme maps. -/
theorem affineSliceRestrictionIso_pasting (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    (affineSliceRestrictionIso hS g h_local a b s s' h).hom ≫
        Functor.whiskerRight (affineSliceInverseImageIso hS g h_local s).hom
          (Over.pullback ((smallEtaleTopology X).yoneda.map a)) =
      Functor.whiskerLeft (Over.pullback ((smallEtaleTopology Y).yoneda.map b))
        (affineSliceInverseImageIso hS g h_local s').hom ≫
          (localSliceRestrictionIso g a b s s' h).hom := by
  simp only [affineSliceRestrictionIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, Category.assoc,
    ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id', Category.comp_id]

/-- Taking mates of the full `Over.map` square recovers the transported
pullback square. This includes both full TwoIso comparisons. -/
theorem affineSliceRestrictionMap_mate (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s) :
    ((mateEquiv (Over.mapPullbackAdj ((smallEtaleTopology Y).yoneda.map b))
      (Over.mapPullbackAdj ((smallEtaleTopology X).yoneda.map a)))
        (TwoSquare.mk _ _ _ _ (affineSliceRestrictionMap hS g h_local a b s s' h))).natTrans =
      (affineSliceRestrictionIso hS g h_local a b s s' h).hom := by
  sorry

/-- Represented slice objects commute with postcomposition, via the literal
identity on their underlying sheaves and the Yoneda composition law. -/
def affineRepresentedPostMapIso (Z : AlgebraicSpace S)
    {V V' : smallEtaleSite Z} (b : V' ⟶ V) (B : Over V') :
    (Over.post (smallEtaleTopology Z).yoneda).obj ((Over.map b).obj B) ≅
      (Over.map ((smallEtaleTopology Z).yoneda.map b)).obj
        ((Over.post (smallEtaleTopology Z).yoneda).obj B) :=
  Over.isoMk (Iso.refl _) (by exact (smallEtaleTopology Z).yoneda.map_comp B.hom b)

/-- An actual geometric lift, as a morphism into the geometric inverse image
on sheaf slices. This definition uses only the geometric section encoder. -/
def affineGeometricSliceLift (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y} [IsAffine V.left.left]
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (A : Over U) (B : Over V) (l : affineTestGeometricSections g s A.hom B.hom) :
    (Over.post (smallEtaleTopology X).yoneda).obj A ⟶
      (affineGeometricSliceInverseImage hS g s).obj
        ((Over.post (smallEtaleTopology Y).yoneda).obj B) :=
  (etaleSliceEquivalence X U).counitIso.inv.app _ ≫
    (etaleSliceEquivalence X U).functor.map
      ((affineSliceYonedaIso X U A).hom ≫
        ((smallEtaleTopology X).over U).yonedaEquiv.symm
          (affineTestGeometricConjugateSection hS g s A B l))

/-- The very same scheme lift is a lift after restricting the parameters.
The triangle uses `affineChartHom_naturality`, with no affine source assumption. -/
def affineGeometricRestrictedLift
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s)
    (A : Over U') (B : Over V') (l : affineTestGeometricSections g s' A.hom B.hom) :
    affineTestGeometricSections g s ((Over.map a).obj A).hom ((Over.map b).obj B).hom :=
  ⟨l.val, by
    change l.val ≫ (B.hom.left.left ≫ b.left.left) =
      (A.hom.left.left ≫ a.left.left) ≫ affineChartHom g s
    rw [← Category.assoc, l.property]
    simp only [Category.assoc]
    rw [affineChartHom_naturality g a b s s' h.symm]⟩

/-- On affine represented tests the full restriction map sends the actual
scheme lift to the same lift in the commuting chart square. This records the
geometric computation of the transported full comparison, rather than merely
restating that the reconstructed scheme maps form a square. -/
theorem affineSliceRestrictionMap_representable (hS : IsTerminal S)
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ A, IsLocalHom (g.structureMap.hom.app A).hom)
    {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
    [IsAffine V.left.left] [IsAffine V'.left.left]
    (a : U' ⟶ U) (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (s' : etaleRepresentable U' ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (h : s' ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b) =
      (smallEtaleTopology X).yoneda.map a ≫ s)
    (A : Over U') (B : Over V') [IsAffine B.left.left.left]
    (l : affineTestGeometricSections g s' A.hom B.hom) :
    (Over.map ((smallEtaleTopology X).yoneda.map a)).map
        (affineGeometricSliceLift hS g s' A B l) ≫
        (affineSliceRestrictionMap hS g h_local a b s s' h).app
          ((Over.post (smallEtaleTopology Y).yoneda).obj B) ≫
        (affineGeometricSliceInverseImage hS g s).map (affineRepresentedPostMapIso Y b B).inv =
      (affineRepresentedPostMapIso X a A).inv ≫
        affineGeometricSliceLift hS g s ((Over.map a).obj A) ((Over.map b).obj B)
          (affineGeometricRestrictedLift g a b s s' h A B l) := by
  sorry

end AffineComparison

/-- The identity chart on a scheme regarded as an algebraic space. -/
def selfChart (T : Over S) : smallEtaleSite (ofOver T) := smallEtaleSite.mk (𝟙 (ofOver T))

set_option backward.isDefEq.respectTransparency false in
/-- The identity chart is terminal. Its universal map is the Yoneda preimage of
the structure arrow of the input chart. -/
def selfChartIsTerminal (T : Over S) : IsTerminal (selfChart T) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.CostructuredArrow.homMk (ofOverPreimage U.hom) trivial (by
      change ofOverMap (ofOverPreimage U.hom) ≫ 𝟙 (ofOver T) = U.hom
      rw [Category.comp_id, ofOverMap_preimage]))
    (fun U a ↦ by
      apply MorphismProperty.CostructuredArrow.Hom.ext
      apply yoneda.map_injective
      have hw := a.w
      change ofOverMap a.left ≫ 𝟙 (ofOver T) = U.hom at hw
      erw [Category.comp_id] at hw
      exact hw.trans (ofOverMap_preimage U.hom).symm)

/-- Inverse image preserves the terminal representable, so the parameter for a
map to a represented target is canonical on every source chart. -/
def selfChartInverseIsTerminal {T : Over S}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite (ofOver T))) :
    IsTerminal (g.toTopos.inverseImage.obj (etaleRepresentable (selfChart T))) :=
  IsTerminal.isTerminalObj g.toTopos.inverseImage _
    (IsTerminal.isTerminalObj (smallEtaleTopology (ofOver T)).yoneda _ (selfChartIsTerminal T))

/-- The presenting scheme is an étale chart. -/
def presentationChart (P : Presentation X) : smallEtaleSite X :=
  smallEtaleSite.mk P.atlas ((SmallEtale.etale_iff P.atlas).2 P.atlas_etale)

/-- The relation scheme is an étale chart using the first projection. -/
def presentationRelationChart (P : Presentation X) : smallEtaleSite X :=
  smallEtaleSite.mk (ofOverMap P.R.t ≫ P.atlas)
    (@smallEtaleSite.etale_precomp S X P.R.left P.U P.R.t P.etale_t P.atlas
      ((SmallEtale.etale_iff P.atlas).2 P.atlas_etale))

/-- The first projection of the kernel pair is an arrow of charts. -/
def presentationRelationFst (P : Presentation X) :
    presentationRelationChart P ⟶ presentationChart P :=
  MorphismProperty.CostructuredArrow.homMk P.R.t trivial rfl

/-- The second projection of the kernel pair is an arrow of charts. -/
def presentationRelationSnd (P : Presentation X) :
    presentationRelationChart P ⟶ presentationChart P :=
  MorphismProperty.CostructuredArrow.homMk P.R.s trivial (by exact P.isKernelPair.w.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruct the actual local map on the presentation of the source, for an
affine scheme target over the terminal base. -/
def affineTargetAtlasHom {S : Scheme.{u}} (hS : IsTerminal S) {X : AlgebraicSpace S}
    (P : Presentation X) {T : Over S} [IsAffine T.left]
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite (ofOver T))) :
    P.U ⟶ T := by
  letI : IsAffine (selfChart T).left.left := ‹IsAffine T.left›
  exact Over.homMk
    (affineChartHom g (U := presentationChart P) (V := selfChart T)
      ((selfChartInverseIsTerminal g).from _))
    (hS.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Terminality identifies the two restricted parameters, so the reconstructed
map on the atlas equalizes the two projections of its relation. -/
theorem affineTargetAtlasHom_equalizes {S : Scheme.{u}} (hS : IsTerminal S)
    {X : AlgebraicSpace S} (P : Presentation X) {T : Over S} [IsAffine T.left]
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite (ofOver T))) :
    P.R.t ≫ affineTargetAtlasHom hS P g = P.R.s ≫ affineTargetAtlasHom hS P g := by
  letI : IsAffine (selfChart T).left.left := ‹IsAffine T.left›
  let e := selfChartInverseIsTerminal g
  have fac (a : presentationRelationChart P ⟶ presentationChart P) :
      a.left.left ≫ affineChartHom g (U := presentationChart P) (V := selfChart T) (e.from _) =
        affineChartHom g (U := presentationRelationChart P) (V := selfChart T) (e.from _) := by
    have h := affineChartHom_naturality g a (𝟙 (selfChart T)) (e.from _) (e.from _)
      (e.hom_ext _ _)
    change _ = _ ≫ 𝟙 ((selfChart T).left.left) at h
    erw [Category.comp_id] at h
    exact h
  exact Over.OverMorphism.ext ((fac (presentationRelationFst P)).trans
    (fac (presentationRelationSnd P)).symm)

/-- Descend the reconstructed map on a presenting scheme to the given source
algebraic space, when the target is represented by an affine scheme. -/
@[no_expose]
def affineTargetHom {S : Scheme.{u}} (hS : IsTerminal S) {X : AlgebraicSpace S}
    (P : Presentation X) {T : Over S} [IsAffine T.left]
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite (ofOver T))) :
    X ⟶ ofOver T :=
  P.homDesc (ofOverMap (affineTargetAtlasHom hS P g)) (by
    change yoneda.map P.R.t ≫ yoneda.map (affineTargetAtlasHom hS P g) =
      yoneda.map P.R.s ≫ yoneda.map (affineTargetAtlasHom hS P g)
    rw [← Functor.map_comp, ← Functor.map_comp, affineTargetAtlasHom_equalizes])

/-- Descent recovers the specified local map on the atlas. -/
theorem affineTargetHom_comp_atlas {S : Scheme.{u}} (hS : IsTerminal S)
    {X : AlgebraicSpace S} (P : Presentation X) {T : Over S} [IsAffine T.left]
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite (ofOver T))) :
    P.atlas ≫ affineTargetHom hS P g = ofOverMap (affineTargetAtlasHom hS P g) :=
  P.homDesc_comp_atlas _ _

end EtaleReconstruction

/-- Component of the inverse-image structure-sheaf map of a morphism of small étale ringed
topoi of algebraic spaces over `Spec ℤ`. -/
def toposHomStructureMapApp
    {X Y : AlgebraicSpace (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (U : (smallEtaleSite X)ᵒᵖ) :=
  (g.structureMap.hom.app U).hom

section UnitsBridge

set_option backward.isDefEq.respectTransparency false

/-! The units object is presented as the subsheaf of invertible sections.  This
ring-valued version also applies to the (not bundled as commutative) inverse image
used by `ToposHom`.  No inverse unit is chosen to define its sections or maps. -/
namespace EtaleReconstruction.RingUnits

open CategoryTheory.Sheaf.InternalRing

universe c d w

variable {C : Type c} [Category.{d} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget RingCat.{w})]

-- Expose the bundled ring structure on the definitionally equal forgotten carrier.
local instance underlyingRing (R : Sheaf J RingCat.{w}) (U : Cᵒᵖ) :
    Ring ((underlying R).obj.obj U) := inferInstanceAs (Ring (R.obj.obj U))

/-- Invertible sections, with the restrictions inherited from the ring sheaf. -/
def subfunctor (R : Sheaf J RingCat.{w}) : Subfunctor (underlying R).obj where
  obj U := {x | IsUnit (x : R.obj.obj U)}
  map f := fun _ hx ↦ hx.map (R.obj.map f).hom

/-- Invertibility is local, and inverses glue uniquely. -/
theorem subfunctor_isSheaf (R : Sheaf J RingCat.{w}) :
    Presheaf.IsSheaf J (subfunctor R).toFunctor := by
  classical
  rw [isSheaf_iff_isSheaf_of_type]
  have hR := (isSheaf_iff_isSheaf_of_type J _).mp (underlying R).property
  refine ((subfunctor R).isSeparated hR.isSeparated).isSheaf ?_
  intro U T hT x hx
  let a := x.map (subfunctor R).ι
  have ha : a.Compatible := hx.map _
  let b : Presieve.FamilyOfElements (underlying R).obj T.arrows :=
    fun V f hf ↦ ↑((x f hf).property.unit⁻¹)
  have hb : b.Compatible := by
    intro V₁ V₂ V₃ f₁ f₂ g₁ g₂ h₁ h₂ e
    have he : Units.map (R.obj.map f₁.op).hom.toMonoidHom (x g₁ h₁).property.unit =
        Units.map (R.obj.map f₂.op).hom.toMonoidHom (x g₂ h₂).property.unit := by
      apply Units.ext
      change (R.obj.map f₁.op).hom (x g₁ h₁).val =
        (R.obj.map f₂.op).hom (x g₂ h₂).val
      exact congrArg Subtype.val (hx f₁ f₂ h₁ h₂ e)
    exact congrArg (fun z : (R.obj.obj (op V₃))ˣ ↦ (↑(z⁻¹) : R.obj.obj (op V₃))) he
  let s := (hR T hT).amalgamate a ha
  let t := (hR T hT).amalgamate b hb
  have hs (V) (f : V ⟶ U) (hf : T f) :
      R.obj.map f.op s = (x f hf).val :=
    (hR T hT).valid_glue ha f hf
  have ht (V) (f : V ⟶ U) (hf : T f) :
      R.obj.map f.op t = (↑((x f hf).property.unit⁻¹) : (underlying R).obj.obj (op V)) :=
    (hR T hT).valid_glue hb f hf
  have hst : s * t = 1 := by
    apply (hR T hT).isSeparatedFor.ext
    intro V f hf
    change (R.obj.map f.op).hom (s * t) = (R.obj.map f.op).hom 1
    rw [map_mul, map_one, hs V f hf, ht V f hf]
    exact (x f hf).property.mul_val_inv
  have hts : t * s = 1 := by
    apply (hR T hT).isSeparatedFor.ext
    intro V f hf
    change (R.obj.map f.op).hom (t * s) = (R.obj.map f.op).hom 1
    rw [map_mul, map_one, ht V f hf, hs V f hf]
    exact (x f hf).property.val_inv_mul
  refine ⟨⟨s, ⟨⟨s, t, hst, hts⟩, rfl⟩⟩, ?_⟩
  intro V f hf
  exact Subtype.ext (hs V f hf)

/-- The actual type-valued units sheaf of a ring sheaf. -/
def sheaf (R : Sheaf J RingCat.{w}) : Sheaf J (Type w) :=
  ⟨(subfunctor R).toFunctor, subfunctor_isSheaf R⟩

/-- Inclusion of invertible sections in all ring sections. -/
def inclusion (R : Sheaf J RingCat.{w}) : sheaf R ⟶ underlying R :=
  ⟨{ app := fun _ ↦ TypeCat.ofHom Subtype.val
     naturality := fun _ _ _ ↦ rfl }⟩

/-- The map on units induced by the specified ring-sheaf map. -/
def map {R Q : Sheaf J RingCat.{w}} (a : R ⟶ Q) : sheaf R ⟶ sheaf Q :=
  ⟨{ app := fun U ↦ TypeCat.ofHom fun x ↦
        ⟨a.hom.app U x.val, x.property.map (a.hom.app U).hom⟩
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro x
       apply Subtype.ext
       exact ConcreteCategory.congr_hom (a.hom.naturality f) x.val }⟩

/-- The map on units is compatible with the inclusions. -/
theorem map_inclusion {R Q : Sheaf J RingCat.{w}} (a : R ⟶ Q) :
    map a ≫ inclusion Q = inclusion R ≫ (sheafCompose J (forget RingCat)).map a := rfl

/-- A ring-sheaf map reflects units on every object precisely when its
canonical square of unit inclusions is a pullback of sheaves. -/
theorem isLocal_iff_isPullback {R Q : Sheaf J RingCat.{w}} (a : R ⟶ Q) :
    (∀ U, IsLocalHom (a.hom.app U).hom) ↔
      IsPullback (map a) (inclusion R) (inclusion Q)
        ((sheafCompose J (forget RingCat)).map a) := by
  rw [← IsPullback.map_iff (sheafToPresheaf J (Type w)) (map_inclusion a),
    IsPullback.iff_app]
  constructor
  · intro h U
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rintro x y ⟨_, he⟩
      exact Subtype.ext he
    · intro x y he
      have hy : IsUnit ((a.hom.app U).hom y) := he ▸ x.property
      refine ⟨⟨y, (h U).map_nonunit y hy⟩, ?_, rfl⟩
      exact Subtype.ext he.symm
  · intro h U
    refine ⟨fun y hy ↦ ?_⟩
    obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback (h U) ⟨_, hy⟩ y rfl
    exact hz ▸ z.property

end EtaleReconstruction.RingUnits

namespace EtaleReconstruction

open CategoryTheory.Sheaf.InternalRing MonoidalCategory CartesianMonoidalCategory

attribute [local instance] RingUnits.underlyingRing

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The specified inverse-image map from units into the pulled-back ring. -/
def inverseImageUnitsInclusion
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :=
  g.toTopos.inverseImage.map (RingUnits.inclusion.{u + 1, u, u} (structureSheaf Y)) ≫
    g.toTopos.ringInverseImageForgetIso.inv.app (structureSheaf Y)

/-- Left exactness preserves the equations defining a two-sided inverse. -/
theorem inverseImageUnitsInclusion_isUnit
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (U : (smallEtaleSite X)ᵒᵖ)
    (x : (g.toTopos.inverseImage.obj (RingUnits.sheaf.{u + 1, u, u} (J := smallEtaleTopology Y) (structureSheaf Y))).obj.obj U) :
    @IsUnit ((g.toTopos.ringInverseImage.obj (structureSheaf Y)).obj.obj U)
      inferInstance ((inverseImageUnitsInclusion g).hom.app U x) := by
  classical
  let F := g.toTopos.inverseImage
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  let R := structureSheaf Y
  let H : Sheaf (smallEtaleTopology Y) (Type u) := RingUnits.sheaf.{u + 1, u, u} R
  let P : Sheaf (smallEtaleTopology Y) (Type u) :=
    (sheafCompose (smallEtaleTopology Y) (forget RingCat.{u})).obj R
  let i : H ⟶ P := RingUnits.inclusion.{u + 1, u, u} R
  let j : H ⟶ P :=
    ⟨{ app := fun V ↦ TypeCat.ofHom fun z ↦ ↑(z.property.unit⁻¹)
       naturality := by
         intro V W f
         apply ConcreteCategory.hom_ext
         intro z
         have he : Units.map (R.obj.map f).hom.toMonoidHom z.property.unit =
             (H.obj.map f z).property.unit := by
           apply Units.ext
           rfl
         exact (congrArg (fun z : (R.obj.obj W)ˣ ↦ (↑(z⁻¹) : R.obj.obj W)) he).symm }⟩
  have hij : lift i j ≫ mul R = toUnit H ≫ one R := by
    ext V z
    change (z.val : R.obj.obj V) * (z.property.unit⁻¹).val = 1
    exact z.property.mul_val_inv
  have hji : lift j i ≫ mul R = toUnit H ≫ one R := by
    ext V z
    change ((z.property.unit⁻¹).val : R.obj.obj V) * z.val = 1
    exact z.property.val_inv_mul
  have transport (a b : H ⟶ P)
      (h : lift a b ≫ mul R = toUnit H ≫ one R) :
      lift (F.map a) (F.map b) ≫ Functor.LaxMonoidal.μ F _ _ ≫ F.map (mul R) =
        toUnit (F.obj H) ≫ Functor.LaxMonoidal.ε F ≫ F.map (one R) := by
    rw [Functor.Monoidal.lift_μ_assoc, ← F.map_comp, h, F.map_comp]
    rw [← Functor.Monoidal.toUnit_ε_assoc]
  let a : (g.toTopos.ringInverseImage.obj R).obj.obj U := (F.map i).hom.app U x
  let b : (g.toTopos.ringInverseImage.obj R).obj.obj U := (F.map j).hom.app U x
  have hab : a * b = (1 : (g.toTopos.ringInverseImage.obj R).obj.obj U) := by
    exact congrArg (fun f ↦ f.hom.app U x) (transport i j hij)
  have hba : b * a = (1 : (g.toTopos.ringInverseImage.obj R).obj.obj U) := by
    exact congrArg (fun f ↦ f.hom.app U x) (transport j i hji)
  have hu : IsUnit (a : (g.toTopos.ringInverseImage.obj R).obj.obj U) :=
    ⟨⟨a, b, hab, hba⟩, rfl⟩
  have he : (inverseImageUnitsInclusion g).hom.app U x = a := by
    simp [inverseImageUnitsInclusion, MorphismOfTopoiIn.ringInverseImageForgetIso,
      MorphismOfTopoiIn.internalRingInverseImageForgetIso, Functor.mapRingOfFiniteProductsForgetIso,
      fromInternalForgetIso, toInternalForgetIso, a, F, i, R] <;> rfl
  exact he.symm ▸ hu

/-- Canonical comparison from inverse image of units to units of inverse image.
Its underlying function is the inverse image of the inclusion, with the canonical
ring-forget comparison; only membership in the units subsheaf needs a proof. -/
def inverseImageUnitsComparison
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    g.toTopos.inverseImage.obj (RingUnits.sheaf.{u + 1, u, u} (J := smallEtaleTopology Y) (structureSheaf Y)) ⟶
      RingUnits.sheaf.{u + 1, u, u} (J := smallEtaleTopology X)
        (g.toTopos.ringInverseImage.obj (structureSheaf Y)) :=
  ⟨{ app := fun U ↦ TypeCat.ofHom fun x ↦
        ⟨(inverseImageUnitsInclusion g).hom.app U x,
          inverseImageUnitsInclusion_isUnit g U x⟩
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro x
       apply Subtype.ext
       exact ConcreteCategory.congr_hom ((inverseImageUnitsInclusion g).hom.naturality f) x }⟩

/-- Compatibility of the actual comparison with the units inclusions. -/
theorem inverseImageUnitsComparison_inclusion
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    inverseImageUnitsComparison g ≫
        RingUnits.inclusion.{u + 1, u, u} (g.toTopos.ringInverseImage.obj (structureSheaf Y)) =
      inverseImageUnitsInclusion g := rfl

/-- Inverse image preserves the units object, since it preserves finite limits.
This is a named obligation on a specified map, rather than a choice of comparison. -/
theorem inverseImageUnitsComparison_isIso
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    IsIso (inverseImageUnitsComparison g) := by
  sorry

/-- The upper edge of the actual units square of a ringed-topos morphism. -/
def toposHomUnitsMap
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    g.toTopos.inverseImage.obj (RingUnits.sheaf.{u + 1, u, u} (J := smallEtaleTopology Y) (structureSheaf Y)) ⟶
      RingUnits.sheaf.{u + 1, u, u} (J := smallEtaleTopology X) (structureSheaf X) :=
  inverseImageUnitsComparison g ≫ RingUnits.map.{u + 1, u, u} g.structureMap

/-- The actual units square commutes with the given structure morphism. -/
theorem toposHomUnitsMap_inclusion
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    toposHomUnitsMap g ≫ RingUnits.inclusion.{u + 1, u, u} (structureSheaf X) =
      g.toTopos.inverseImage.map (RingUnits.inclusion.{u + 1, u, u} (structureSheaf Y)) ≫
        g.underlyingMap := by
  rfl

/-- Objectwise locality is precisely the actual pullback square of sheaves.
All four vertices are the actual inverse-image units, source units,
inverse-image structure sheaf and source structure sheaf. -/
theorem toposHom_isLocal_iff_unitsSheafSquare
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    (∀ U, IsLocalHom (g.structureMap.hom.app U).hom) ↔
      IsPullback (toposHomUnitsMap g)
        (g.toTopos.inverseImage.map (RingUnits.inclusion.{u + 1, u, u} (structureSheaf Y)))
        (RingUnits.inclusion.{u + 1, u, u} (structureSheaf X)) g.underlyingMap := by
  rw [RingUnits.isLocal_iff_isPullback g.structureMap]
  letI := inverseImageUnitsComparison_isIso g
  let e₁ := asIso (inverseImageUnitsComparison g)
  let e₃ := (g.toTopos.ringInverseImageForgetIso.app (structureSheaf Y)).symm
  constructor
  · intro h
    apply h.of_iso' e₁ (Iso.refl _) e₃ (Iso.refl _)
    · simp only [Iso.refl_hom, Category.comp_id]
      rfl
    · exact inverseImageUnitsComparison_inclusion g
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id]
      rfl
  · intro h
    apply h.of_iso e₁ (Iso.refl _) e₃ (Iso.refl _)
    · simp only [Iso.refl_hom, Category.comp_id]
      rfl
    · exact (inverseImageUnitsComparison_inclusion g).symm
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id]
      rfl

end EtaleReconstruction

/-- The original objectwise units-square criterion. -/
theorem toposHom_isLocal_iff_unitsSquare
    {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    (∀ U, IsLocalHom (g.structureMap.hom.app U).hom) ↔
      ∀ U, Units.Square.IsCartesian (g.structureMap.hom.app U).hom.toMonoidHom := by
  simp only [Units.Square.isCartesian_iff_isLocalHom]
  constructor <;> intro h U <;> exact ⟨(h U).map_nonunit⟩

end UnitsBridge

/-- Every objectwise-local morphism of small étale ringed topoi of algebraic spaces over
`Spec ℤ` is `2`-isomorphic to the morphism induced by a unique morphism of algebraic spaces. -/
theorem existsUnique_algebraicSpaceHom_of_smallEtale_locallyRingedTopos
    {X Y : AlgebraicSpace (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    (h_local : ∀ U, IsLocalHom (toposHomStructureMapApp g U)) :
    ExistsUnique fun f : X ⟶ Y ↦
      Nonempty (RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u}
        g (ringedToposHom f)) :=
  sorry

/-- A morphism of small étale ringed topoi of algebraic spaces over `Spec ℤ` is objectwise
local if and only if it is `2`-isomorphic to the morphism induced by a unique morphism of
algebraic spaces. -/
theorem smallEtaleLocallyRingedTopos_fullyFaithful
    {X Y : AlgebraicSpace (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y)) :
    (∀ U, IsLocalHom (toposHomStructureMapApp g U)) ↔
      ExistsUnique fun f : X ⟶ Y ↦
        Nonempty (RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u}
          g (ringedToposHom f)) := by
  constructor
  · exact existsUnique_algebraicSpaceHom_of_smallEtale_locallyRingedTopos g
  · intro h
    sorry

/-- Each component of the inverse-image structure-sheaf map of an equivalence of small
étale ringed topoi of algebraic spaces over `Spec ℤ` is a local ring homomorphism. -/
theorem toposHomStructureMapApp_isLocalHom_of_isEquivalence
    {X Y : AlgebraicSpace (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    [g.IsEquivalence] (U : (smallEtaleSite X)ᵒᵖ) :
    IsLocalHom (toposHomStructureMapApp g U) :=
  sorry

/-- Every equivalence of small étale ringed topoi of algebraic spaces over `Spec ℤ` is
`2`-isomorphic to the morphism induced by a unique morphism of algebraic spaces. -/
theorem existsUnique_algebraicSpaceHom_of_smallEtale_ringedTopos_isEquivalence
    {X Y : AlgebraicSpace (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    [g.IsEquivalence] :
    ExistsUnique fun f : X ⟶ Y ↦
      Nonempty (RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u}
        g (ringedToposHom f)) :=
  sorry

/-- A morphism of algebraic spaces over `Spec ℤ` whose induced small étale ringed-topos
morphism is `2`-isomorphic to a ringed-topos equivalence is an isomorphism. -/
theorem isIso_of_smallEtale_ringedTopos_twoIso
    {X Y : AlgebraicSpace (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    [g.IsEquivalence] {f : X ⟶ Y}
    [Nonempty (RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u}
      g (ringedToposHom f))] :
    IsIso f :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
