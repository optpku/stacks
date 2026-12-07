module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.FlatCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.SquareDirect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion

/-!
# Base change for conormal sheaves of immersions of algebraic spaces

The canonical comparison `f^* C_{Z'/X'} ⟶ C_{Z/X}` associated to a cartesian
square of immersions of algebraic spaces is an epimorphism, and is an
isomorphism when the ambient morphism is flat.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal

variable {S : Scheme.{u}}
variable {Z X Z' X' : AlgebraicSpace S}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
variable [IsImmersion i] [IsImmersion i']

set_option backward.isDefEq.respectTransparency false in
/-- The fixed kernel comparison recovers the actual pulled ideal inclusion.
No invertibility or choice of a comparison map is needed. -/
@[reassoc]
theorem pulledIdealToIdeal_comp_inclusion
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    pulledIdealToIdeal sq ≫ idealSheafι i =
      IdealSubobject.pullbackMap (idealSheafSubobject i') g := by
  unfold pulledIdealToIdeal idealSheaf_spec idealSheafι
  rw [Category.assoc, kernelSubobject_arrow', kernel.lift_ι]

/-- Evaluation of the kernel comparison uses the same ambient section as the
pulled ideal inclusion. -/
theorem pulledIdealToIdeal_inclusion_app
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g)
    (U : (smallEtaleSite X)ᵒᵖ)
    (s : ((Modules.pullback g).obj (idealSheaf i')).val.obj U) :
    (idealSheafι i).val.app U ((pulledIdealToIdeal sq).val.app U s) =
      (IdealSubobject.pullbackMap (idealSheafSubobject i') g).val.app U s :=
  congrArg (fun k ↦ k.val.app U s) (pulledIdealToIdeal_comp_inclusion sq)

/-- The canonical comparison `f^* C_{Z'/X'} ⟶ C_{Z/X}` of a cartesian square of
immersions of algebraic spaces is an epimorphism. -/
theorem map_epi_of_isPullback (sq : IsPullback f i i' g) :
    Epi (map sq.toCommSq) :=
  sorry

/-- If the ambient morphism `g` is flat, the canonical comparison of conormal
sheaves associated to a cartesian square of immersions of algebraic spaces is an
isomorphism. -/
theorem map_isIso_of_isPullback_of_flat [Flat g] (sq : IsPullback f i i' g) :
    IsIso (map sq.toCommSq) :=
  sorry


set_option backward.isDefEq.respectTransparency false in
/-- Flat base change identifies the actual ambient ideal quotients of a cartesian
square of closed immersions. This is the closed-immersion comparison before
pulling back to the closed fibre. -/
theorem idealQuotientMap_isIso_of_isPullback_of_flat
    {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat g]
    (sq : IsPullback f i i' g) : IsIso (idealQuotientMap sq.toCommSq) := by
  let a := idealQuotientMap sq.toCommSq
  -- Retain all morphisms of source charts, even between different squares.
  let G : InducedCategory (smallEtaleSite X)
      (fun c : PullbackFactory.Squares.Square g ↦ c.geometric.left) ⥤ smallEtaleSite X :=
    inducedFunctor (fun c : PullbackFactory.Squares.Square g ↦ c.geometric.left)
  letI : G.Full := InducedCategory.full _
  letI : G.Faithful := InducedCategory.faithful _
  letI : G.IsCoverDense (smallEtaleTopology X) := by
    constructor
    intro U
    apply (smallEtaleTopology X).superset_covering ?_
      ((MeromorphicConstruction.SquareDirect.sourceCoverDense g).is_cover U)
    rintro W q ⟨⟨c, l, m, fac⟩⟩
    exact ⟨⟨c, l, m, fac⟩⟩
  let a' := (SheafOfModules.toSheaf (structureSheaf X)).map a
  haveI : IsIso (Functor.whiskerLeft G.op a'.hom) := by
    have hi (c : (InducedCategory (smallEtaleSite X)
        (fun c : PullbackFactory.Squares.Square g ↦ c.geometric.left))ᵒᵖ) :
        IsIso ((Functor.whiskerLeft G.op a'.hom).app c) := by
      let d := c.unop.geometric
      letI : IsAffine d.left.left.left := by
        change IsAffine (Scheme.Spec.obj _)
        infer_instance
      letI : IsAffine d.right.left.left := by
        change IsAffine (Scheme.Spec.obj _)
        infer_instance
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact FlatCharts.idealQuotientMap_affineSquare_bijective sq (U := d.left) d.right d.map d.w
    letI := hi
    exact NatIso.isIso_of_isIso_app _
  haveI : IsIso a' := Functor.IsCoverDense.iso_of_restrict_iso (G := G) a' inferInstance
  haveI : IsIso a'.hom := inferInstanceAs
    (IsIso ((sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat).map a'))
  apply Modules.isIso_of_chart_app a
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (a'.hom.app (op U))


set_option maxRecDepth 4096

/-- On an étale cartesian square of closed immersions, a kernel section is the
same scalar on the postcomposed chart. -/
theorem etaleKernelSection_mem {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (U : smallEtaleSite X)
    (s : (idealSheaf i).val.obj (op U)) :
    ((idealSectionsIso i (op U)).hom s).val ∈
      LinearMap.ker
        ((SheafOfModules.evaluation (structureSheaf X')
          (op ((etaleRestriction g).obj U))).map (idealSheafMap i')).hom := sorry

/-- Retain the scalar and its kernel membership on the old étale chart. -/
def etaleKernelSection {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (U : smallEtaleSite X)
    (s : (idealSheaf i).val.obj (op U)) :
    (idealSheaf i').val.obj (op ((etaleRestriction g).obj U)) :=
  (idealSectionsIso i' (op ((etaleRestriction g).obj U))).inv
    ⟨((idealSectionsIso i (op U)).hom s).val, etaleKernelSection_mem sq U s⟩

/-- The explicit kernel-section functions are linear and natural. -/
theorem etaleKernelToPullback_laws {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    let F := idealSheaf i
    let G := (Modules.pullback g).obj (idealSheaf i')
    let φ : ∀ U : (smallEtaleSite X)ᵒᵖ, F.val.obj U → G.val.obj U :=
      fun U s ↦ pullbackSection g (idealSheaf i') U.unop (etaleKernelSection sq U.unop s)
    (∀ U x y, φ U (x + y) = φ U x + φ U y) ∧
    (∀ U (r : (structureSheaf X).obj.obj U) x, φ U (r • x) = r • φ U x) ∧
    (∀ {U V : (smallEtaleSite X)ᵒᵖ} (h : U ⟶ V) (x : F.val.obj U),
      φ V (F.val.map h x) = G.val.map h (φ U x)) := sorry

/-- Map an actual ideal section into the pullback of the old kernel. -/
def etaleKernelToPullback {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    idealSheaf i ⟶ (Modules.pullback g).obj (idealSheaf i') where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦ pullbackSection g (idealSheaf i') U.unop
            (etaleKernelSection sq U.unop s)
          map_add' := (etaleKernelToPullback_laws sq).1 U
          map_smul' := (etaleKernelToPullback_laws sq).2.1 U }
      naturality := by
        intro U V h
        ext x
        exact (etaleKernelToPullback_laws sq).2.2 h x }

/-- The old quotient kills the new ideal-square action. -/
theorem etaleQuotientKernelMap_w {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    Modules.idealAction (idealSheafSubobject i) (idealSheaf i) ≫
      etaleKernelToPullback sq ≫
        (Modules.pullback g).map
          (Modules.quotientByIdeal.π (idealSheafSubobject i') (idealSheaf i')) = 0 := sorry

/-- The inverse closed conormal-quotient comparison is cokernel descent of
literal kernel sections, rather than an inverse selected from `IsIso`. -/
def etaleQuotientMapInv {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i) ⟶
      (Modules.pullback g).obj
        (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i')) :=
  cokernel.desc _
    (etaleKernelToPullback sq ≫ (Modules.pullback g).map
      (Modules.quotientByIdeal.π (idealSheafSubobject i') (idealSheaf i')))
    (etaleQuotientKernelMap_w sq)

/-- The compatible-open reduction of an étale cartesian square is cartesian. -/
theorem etaleRestrictedSq_isPullback [Etale g] (sq : IsPullback f i i' g) :
    IsPullback f (liftToCompatibleOpen sq.toCommSq) (IsImmersion.liftCoborder i')
      (restrictToCompatibleOpen i i' g) := by
  letI := (compatibleOpen i i' g).isOpenImmersion
  apply IsPullback.of_isLimit' (restrictedSq sq.toCommSq)
  let lift : ∀ s : PullbackCone (IsImmersion.liftCoborder i')
      (restrictToCompatibleOpen i i' g), s.pt ⟶ Z := fun s ↦
    sq.lift s.fst (s.snd ≫ (compatibleOpen i i' g).ι) (by
      calc
        s.fst ≫ i' = (s.fst ≫ IsImmersion.liftCoborder i') ≫
            (IsImmersion.coborderRange i').ι := by
          rw [Category.assoc, IsImmersion.liftCoborder_comp]
        _ = (s.snd ≫ restrictToCompatibleOpen i i' g) ≫
            (IsImmersion.coborderRange i').ι := congrArg (fun k ↦ k ≫ _) s.condition
        _ = (s.snd ≫ (compatibleOpen i i' g).ι) ≫ g := by
          rw [Category.assoc, restrictToCompatibleOpen_comp, Category.assoc])
  refine PullbackCone.IsLimit.mk _ lift (fun s ↦ sq.lift_fst _ _ _) (fun s ↦ ?_)
    (fun s m hm₁ hm₂ ↦ ?_)
  · apply (cancel_mono (compatibleOpen i i' g).ι).mp
    simp only [Category.assoc, liftToCompatibleOpen_comp]
    exact sq.lift_snd _ _ _
  · apply sq.hom_ext
    · exact hm₁.trans (sq.lift_fst _ _ _).symm
    · calc
        m ≫ i = (m ≫ liftToCompatibleOpen sq.toCommSq) ≫
            (compatibleOpen i i' g).ι := by
          rw [Category.assoc, liftToCompatibleOpen_comp]
        _ = s.snd ≫ (compatibleOpen i i' g).ι := congrArg (fun k ↦ k ≫ _) hm₂
        _ = lift s ≫ i := (sq.lift_snd _ _ _).symm


/-- The ambient map in the compatible-open reduction is étale. -/
theorem etale_restrictToCompatibleOpen [Etale g] :
    Etale (restrictToCompatibleOpen i i' g) := by
  letI := (compatibleOpen i i' g).isOpenImmersion
  letI := (IsImmersion.coborderRange i').isOpenImmersion
  letI : Etale ((compatibleOpen i i' g).ι ≫ g) := Etale.etale_comp _ _
  exact Etale.of_comp_eq _ _ _ (restrictToCompatibleOpen_comp i i' g)

/-- The two explicit closed-immersion quotient comparisons are inverse. -/
theorem etaleQuotientIso_laws {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    idealQuotientMap sq.toCommSq ≫ etaleQuotientMapInv sq = 𝟙 _ ∧
      etaleQuotientMapInv sq ≫ idealQuotientMap sq.toCommSq = 𝟙 _ := sorry

/-- Étale quotient comparison, with both maps specified before taking pullbacks. -/
def etaleQuotientIso {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    (Modules.pullback g).obj
        (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i')) ≅
      Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i) where
  hom := idealQuotientMap sq.toCommSq
  inv := etaleQuotientMapInv sq
  hom_inv_id := by exact (etaleQuotientIso_laws sq).1
  inv_hom_id := by exact (etaleQuotientIso_laws sq).2

/-- Étale conormal base change as a composite of the specified quotient and
pullback comparisons. No inverse is selected from an invertibility claim. -/
def mapEtaleIso [Etale g] (sq : IsPullback f i i' g) :
    (Modules.pullback f).obj (conormalSheaf i') ≅ conormalSheaf i := by
  letI := etale_restrictToCompatibleOpen (i := i) (i' := i') (g := g)
  let Q' := Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i'))
    (idealSheaf (IsImmersion.liftCoborder i'))
  let Q := Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i))
    (idealSheaf (IsImmersion.liftCoborder i))
  exact
    (Modules.pullbackCompIso f (IsImmersion.liftCoborder i')).app Q' ≪≫
    (eqToIso (congrArg Modules.pullback (restrictedSq sq.toCommSq).w)).app Q' ≪≫
    ((Modules.pullbackCompIso (liftToCompatibleOpen sq.toCommSq)
      (restrictToCompatibleOpen i i' g)).app Q').symm ≪≫
    (Modules.pullback (liftToCompatibleOpen sq.toCommSq)).mapIso
      (etaleQuotientIso (etaleRestrictedSq_isPullback sq)) ≪≫
    (Modules.pullback (liftToCompatibleOpen sq.toCommSq)).mapIso
      (compatibleOpenQuotientIso sq.toCommSq).symm ≪≫
    (Modules.pullbackCompIso (liftToCompatibleOpen sq.toCommSq)
      (compatibleOpenToCoborder i i' g)).app Q ≪≫
    (eqToIso (congrArg Modules.pullback
      (liftToCompatibleOpen_comp_toCoborder sq.toCommSq))).app Q

/-- The explicit composite retains the original canonical conormal map. -/
@[simp]
theorem mapEtaleIso_hom [Etale g] (sq : IsPullback f i i' g) :
    (mapEtaleIso sq).hom = map sq.toCommSq := sorry

/-- The reverse conormal comparison is the reverse of this explicit composite. -/
def mapEtaleInv [Etale g] (sq : IsPullback f i i' g) :
    conormalSheaf i ⟶ (Modules.pullback f).obj (conormalSheaf i') :=
  (mapEtaleIso sq).inv

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal
