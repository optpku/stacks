module

public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.ChangeOfBase

/-!
# Change of base for presentations of algebraic spaces

Presentations transport along morphisms of base schemes by composition or pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Presentation

/-- An internal equivalence relation from a represented kernel pair: the reflexivity, symmetry
and transitivity morphisms are the Yoneda preimages of the actual kernel-pair lifts. -/
def equivalenceRelationOfYonedaKernelPair {S : Scheme.{u}} {U R : Over S}
    {G : (Over S)ᵒᵖ ⥤ Type u} {f : yoneda.obj U ⟶ G} {p₁ p₂ : R ⟶ U}
    (k : IsKernelPair f (yoneda.map p₁) (yoneda.map p₂)) : EquivalenceRelation p₁ p₂ where
  right_cancellation := fun {V} a b ha hb => yoneda.map_injective
    (k.hom_ext (by simpa using congrArg yoneda.map ha)
      (by simpa using congrArg yoneda.map hb))
  r := Yoneda.fullyFaithful.preimage (k.lift (𝟙 _) (𝟙 _) rfl)
  reflexivity₁ := by
    apply yoneda.map_injective
    simp
  reflexivity₂ := by
    apply yoneda.map_injective
    simp
  s := Yoneda.fullyFaithful.preimage (k.lift (yoneda.map p₂) (yoneda.map p₁) k.w.symm)
  symmetry₁ := by
    apply yoneda.map_injective
    simp
  symmetry₂ := by
    apply yoneda.map_injective
    simp
  c := (IsPullback.of_hasPullback p₂ p₁).cone
  isLimit := (IsPullback.of_hasPullback p₂ p₁).isLimit
  t := Yoneda.fullyFaithful.preimage
    (k.lift (yoneda.map ((IsPullback.of_hasPullback p₂ p₁).cone.fst ≫ p₁))
      (yoneda.map ((IsPullback.of_hasPullback p₂ p₁).cone.snd ≫ p₂))
      (by
        simp only [Functor.map_comp, Category.assoc]
        rw [k.w, ← Category.assoc, ← Functor.map_comp,
          (IsPullback.of_hasPullback p₂ p₁).cone.condition,
          Functor.map_comp, Category.assoc, k.w]))
  transitivity₁ := by
    apply yoneda.map_injective
    simp
  transitivity₂ := by
    apply yoneda.map_injective
    simp

/-- The specified point lift has the prescribed first projection. -/
theorem kernelPairPoint_fst {R U Z : Type u} {t s : R ⟶ U} {f : U ⟶ Z}
    (k : IsKernelPair f t s) (x y : U) (h : f x = f y) :
    t (AlgebraicSpace.pullbackPoint k x y h) = x :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst k.isLimit _

/-- The specified point lift has the prescribed second projection. -/
theorem kernelPairPoint_snd {R U Z : Type u} {t s : R ⟶ U} {f : U ⟶ Z}
    (k : IsKernelPair f t s) (x y : U) (h : f x = f y) :
    s (AlgebraicSpace.pullbackPoint k x y h) = y :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd k.isLimit _

/-- The two projections determine a point of a represented kernel pair. -/
theorem kernelPairPoint_ext {R U Z : Type u} {t s : R ⟶ U} {f : U ⟶ Z}
    (k : IsKernelPair f t s) {a b : R} (ht : t a = t b) (hs : s a = s b) : a = b :=
  PullbackCone.IsLimit.type_ext k.isLimit ht hs

/-- The point of `j(R)` over two points of `j(U)` with the same image in `j_!F`: split off their
common index, apply the original kernel-pair lift of `P`, and view the result over `S'`. -/
def extendBaseKernelPairLift {S S' : Scheme.{u}} {F : AlgebraicSpace S} (g : S ⟶ S')
    (P : Presentation F) {V : Over S'} (x y : V ⟶ (Over.map g).obj P.U)
    (h : ((extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas).app
      (op V) x = ((extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas).app
      (op V) y) :
    V ⟶ (Over.map g).obj P.R.left :=
  let φx := AlgebraicSpace.indexOfHom g x
  let φy := AlgebraicSpace.indexOfHom g y
  let x₀ : Over.mk φx.left ⟶ P.U := AlgebraicSpace.homOverOfHom g x
  let y₀ : Over.mk φy.left ⟶ P.U := AlgebraicSpace.homOverOfHom g y
  have h' : (extendBasePresheafMap g P.atlas).app (op V)
      ⟨φx, x₀⟩ = (extendBasePresheafMap g P.atlas).app (op V) ⟨φy, y₀⟩ := by
    simpa [CategoryTheory.NatTrans.comp_app,
      extendBasePresheafYonedaIso_inv_apply, φx, φy, x₀, y₀] using h
  have hmap :
      (⟨φx, P.atlas.app (op (Over.mk φx.left)) x₀⟩ :
        Σ φ : V ⟶ Over.mk g, F.functorOfPoints.obj (op (Over.mk φ.left))) =
      ⟨φy, P.atlas.app (op (Over.mk φy.left)) y₀⟩ := by
    change (⟨φx, P.atlas.app (op (Over.mk φx.left)) x₀⟩ :
      Σ φ : V ⟶ Over.mk g, F.functorOfPoints.obj (op (Over.mk φ.left))) =
      ⟨φy, P.atlas.app (op (Over.mk φy.left)) y₀⟩ at h'
    exact h'
  have hidx : φx = φy := (Sigma.ext_iff.mp hmap).1
  let y₀' : Over.mk φx.left ⟶ P.U := Eq.mp
    (congrArg (fun ψ : V ⟶ Over.mk g => Over.mk ψ.left ⟶ P.U) hidx.symm) y₀
  have h_atlas_heq : HEq (P.atlas.app (op (Over.mk φx.left)) x₀)
      (P.atlas.app (op (Over.mk φy.left)) y₀) := (Sigma.ext_iff.mp hmap).2
  have transport : ∀ {φx φy : V ⟶ Over.mk g}
      (x : Over.mk φx.left ⟶ P.U) (y : Over.mk φy.left ⟶ P.U)
      (hidx : φx = φy),
      HEq (P.atlas.app (op (Over.mk φx.left)) x)
        (P.atlas.app (op (Over.mk φy.left)) y) →
      P.atlas.app (op (Over.mk φx.left)) x =
        P.atlas.app (op (Over.mk φx.left))
          (Eq.mp (congrArg (fun ψ : V ⟶ Over.mk g => Over.mk ψ.left ⟶ P.U)
            hidx.symm) y) := by
    intro φx φy x y hidx hxy
    cases hidx
    exact eq_of_heq hxy
  have h_atlas : P.atlas.app (op (Over.mk φx.left)) x₀ =
      P.atlas.app (op (Over.mk φx.left)) y₀' := by
    exact transport x₀ y₀ hidx h_atlas_heq
  let z := AlgebraicSpace.pullbackPoint
    (P.isKernelPair.app (op (Over.mk φx.left)))
    (show (yoneda.obj P.U).obj (op (Over.mk φx.left)) from x₀)
    (show (yoneda.obj P.U).obj (op (Over.mk φx.left)) from y₀') h_atlas
  AlgebraicSpace.homOfIndex g φx z

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Product comparison preserves the first projection of a pre-relation. -/
theorem mappedPreRelation_t {S S' : Scheme.{u}} (H : Over S ⥤ Over S')
    {U : Over S} (R : Scheme.PreRelation U) :
    (Scheme.PreRelation.ofHom (H.map R.hom ≫ prodComparison H U U)).t = H.map R.t := by
  change (H.map R.hom ≫ prodComparison H U U) ≫ prod.fst = H.map (R.hom ≫ prod.fst)
  rw [Category.assoc, prodComparison_fst, H.map_comp]

/-- Product comparison preserves the second projection of a pre-relation. -/
theorem mappedPreRelation_s {S S' : Scheme.{u}} (H : Over S ⥤ Over S')
    {U : Over S} (R : Scheme.PreRelation U) :
    (Scheme.PreRelation.ofHom (H.map R.hom ≫ prodComparison H U U)).s = H.map R.s := by
  change (H.map R.hom ≫ prodComparison H U U) ≫ prod.snd = H.map (R.hom ≫ prod.snd)
  rw [Category.assoc, prodComparison_snd, H.map_comp]

/-- The representable identification for extension is natural in the represented object. -/
theorem extendBaseYonedaHom_naturality {S S' : Scheme.{u}} (g : S ⟶ S')
    {X Y : Over S} (f : X ⟶ Y) :
    (extendBasePresheafYonedaIso g X).hom ≫ yoneda.map ((Over.map g).map f) =
      extendBasePresheafMap g (yoneda.map f) ≫ (extendBasePresheafYonedaIso g Y).hom := by
  ext V ⟨φ, a⟩
  apply Over.OverMorphism.ext
  rfl

/-- The extended relation commutes with the extended atlas. -/
theorem extendBaseKernelPair_comm {S S' : Scheme.{u}} {F : AlgebraicSpace S}
    (g : S ⟶ S') (P : Presentation F) :
    yoneda.map (P.R.viewedOver g).t ≫
        ((extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas) =
      yoneda.map (P.R.viewedOver g).s ≫
        ((extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas) := by
  simp only [Scheme.PreRelation.viewedOver, mappedPreRelation_t, mappedPreRelation_s]
  apply (cancel_epi (extendBasePresheafYonedaIso g P.R.left).hom).1
  simp only [← Category.assoc]
  rw [extendBaseYonedaHom_naturality, extendBaseYonedaHom_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  ext V ⟨φ, z⟩
  change (⟨φ, P.atlas.app _ (z ≫ P.R.t)⟩ :
    (extendBasePresheaf g F.functorOfPoints).obj V) = ⟨φ, P.atlas.app _ (z ≫ P.R.s)⟩
  congr 1
  exact ConcreteCategory.congr_hom (NatTrans.congr_app P.isKernelPair.w _) z

/-- The explicit extended kernel-pair lift has first projection `x`. -/
theorem extendBaseKernelPairLift_t {S S' : Scheme.{u}} {F : AlgebraicSpace S}
    (g : S ⟶ S') (P : Presentation F) {V : Over S'}
    (x y : V ⟶ (Over.map g).obj P.U) (h) :
    extendBaseKernelPairLift g P x y h ≫ (P.R.viewedOver g).t = x := by
  simp only [Scheme.PreRelation.viewedOver, mappedPreRelation_t]
  apply Over.OverMorphism.ext
  dsimp only [extendBaseKernelPairLift, AlgebraicSpace.homOfIndex_left, Over.comp_left,
    Over.map_map_left]
  exact congrArg (fun a : Over.mk (AlgebraicSpace.indexOfHom g x).left ⟶ P.U => a.left)
    (kernelPairPoint_fst (P.isKernelPair.app _) _ _ _)

/-- Transport between equal indices preserves the underlying scheme morphism. -/
theorem overIndexTransport_left {S S' : Scheme.{u}} (g : S ⟶ S') {V : Over S'}
    {X : Over S} {φ ψ : V ⟶ Over.mk g} (e : φ = ψ) (a : Over.mk φ.left ⟶ X) :
    (Eq.mp (congrArg (fun θ : V ⟶ Over.mk g => Over.mk θ.left ⟶ X) e) a).left = a.left := by
  cases e
  rfl

/-- The explicit extended kernel-pair lift has second projection `y`. -/
theorem extendBaseKernelPairLift_s {S S' : Scheme.{u}} {F : AlgebraicSpace S}
    (g : S ⟶ S') (P : Presentation F) {V : Over S'}
    (x y : V ⟶ (Over.map g).obj P.U) (h) :
    extendBaseKernelPairLift g P x y h ≫ (P.R.viewedOver g).s = y := by
  simp only [Scheme.PreRelation.viewedOver, mappedPreRelation_s]
  apply Over.OverMorphism.ext
  have hidx : AlgebraicSpace.indexOfHom g x = AlgebraicSpace.indexOfHom g y :=
    congrArg (fun z : (extendBasePresheaf g F.functorOfPoints).obj (op V) => z.1) h
  dsimp only [extendBaseKernelPairLift, AlgebraicSpace.homOfIndex_left, Over.comp_left,
    Over.map_map_left]
  exact (congrArg (fun a : Over.mk (AlgebraicSpace.indexOfHom g x).left ⟶ P.U => a.left)
    (kernelPairPoint_snd (P.isKernelPair.app _) _ _ _)).trans
      (overIndexTransport_left g hidx.symm _)

/-- The extended relation is jointly monic because the original relation is a kernel pair. -/
theorem extendBaseKernelPair_hom_ext {S S' : Scheme.{u}} {F : AlgebraicSpace S}
    (g : S ⟶ S') (P : Presentation F) {V : Over S'}
    {a b : V ⟶ (Over.map g).obj P.R.left}
    (ht : a ≫ (Over.map g).map P.R.t = b ≫ (Over.map g).map P.R.t)
    (hs : a ≫ (Over.map g).map P.R.s = b ≫ (Over.map g).map P.R.s) : a = b := by
  have ht' : a.left ≫ P.R.t.left = b.left ≫ P.R.t.left := congrArg (fun f => f.left) ht
  have hs' : a.left ≫ P.R.s.left = b.left ≫ P.R.s.left := congrArg (fun f => f.left) hs
  have hi : a.left ≫ P.R.left.hom = b.left ≫ P.R.left.hom := by
    simpa only [Category.assoc, Over.w] using congrArg (fun f => f ≫ P.U.hom) ht'
  let a₀ : Over.mk (a.left ≫ P.R.left.hom) ⟶ P.R.left := Over.homMk a.left
  let b₀ : Over.mk (a.left ≫ P.R.left.hom) ⟶ P.R.left := Over.homMk b.left hi.symm
  have hab : a₀ = b₀ := by
    apply kernelPairPoint_ext (P.isKernelPair.app _)
    · exact Over.OverMorphism.ext ht'
    · exact Over.OverMorphism.ext hs'
  exact Over.OverMorphism.ext (congrArg (fun f => f.left) hab)

/-- Local atlas lifts extend in the summand specified by their structure map. -/
theorem extendBaseAtlas_locallySurjective {S S' : Scheme.{u}} {F : AlgebraicSpace S}
    (g : S ⟶ S') (P : Presentation F) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S')
      ((extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas) := by
  letI := P.atlas_locallySurjective
  constructor
  intro V σ
  rcases σ with ⟨φ, s⟩
  rw [GrothendieckTopology.mem_over_iff]
  have hcover := Presheaf.imageSieve_mem (Scheme.etaleTopology.over S) P.atlas s
  rw [GrothendieckTopology.mem_over_iff] at hcover
  refine Scheme.etaleTopology.superset_covering ?_ hcover
  intro W f hf
  rw [Sieve.overEquiv_iff] at hf ⊢
  rcases hf with ⟨z, hz⟩
  let f' : Over.mk (f ≫ V.hom) ⟶ V := Over.homMk f
  let φ' : Over.mk (f ≫ V.hom) ⟶ Over.mk g := f' ≫ φ
  refine ⟨(extendBasePresheafYonedaIso g P.U).hom.app _ ⟨φ', z⟩, ?_⟩
  change (extendBasePresheafMap g P.atlas).app _
      ((extendBasePresheafYonedaIso g P.U).inv.app _
        ((extendBasePresheafYonedaIso g P.U).hom.app _ ⟨φ', z⟩)) =
    (extendBasePresheaf g F.functorOfPoints).map f'.op ⟨φ, s⟩
  have hid : (extendBasePresheafYonedaIso g P.U).inv.app _
      ((extendBasePresheafYonedaIso g P.U).hom.app _ ⟨φ', z⟩) = ⟨φ', z⟩ :=
    ConcreteCategory.congr_hom ((extendBasePresheafYonedaIso g P.U).hom_inv_id_app _) _
  rw [hid]
  change (⟨φ', P.atlas.app _ z⟩ :
    (extendBasePresheaf g F.functorOfPoints).obj _) =
      ⟨f' ≫ φ, F.functorOfPoints.map (AlgebraicSpace.restrictIndex f' φ).op s⟩
  congr 1

/-- Coproduct extension and its representable identification preserve the given kernel pair. -/
theorem extendBase_isKernelPair {S S' : Scheme.{u}} {F : AlgebraicSpace S}
    (g : S ⟶ S') (P : Presentation F) :
    IsKernelPair ((extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas)
      (yoneda.map (P.R.viewedOver g).t) (yoneda.map (P.R.viewedOver g).s) := by
  let relation := P.R.viewedOver g
  exact
    AlgebraicSpace.isPullback_of_pointLift _ _ _ _ (extendBaseKernelPair_comm g P)
      (fun V x y h ↦ show V.unop ⟶ relation.left from extendBaseKernelPairLift g P x y h)
      (fun _ x y h ↦ extendBaseKernelPairLift_t g P x y h)
      (fun _ x y h ↦ extendBaseKernelPairLift_s g P x y h)
      (by
        intro V z x y h ht hs
        change z ≫ relation.t = x at ht
        change z ≫ relation.s = y at hs
        apply extendBaseKernelPair_hom_ext g P
        · simpa only [relation, Scheme.PreRelation.viewedOver, mappedPreRelation_t]
            using ht.trans (extendBaseKernelPairLift_t g P x y h).symm
        · simpa only [relation, Scheme.PreRelation.viewedOver, mappedPreRelation_s]
            using hs.trans (extendBaseKernelPairLift_s g P x y h).symm)

/-- View a presentation over a new base by composing its scheme structure maps. -/
def extendBase {S S' : Scheme.{u}} {F : AlgebraicSpace S} (g : S ⟶ S')
    (P : Presentation F) : Presentation (AlgebraicSpace.extendBase g F) :=
  let scheme := (Over.map g).obj P.U
  let relation := P.R.viewedOver g
  let atlas : yoneda.obj scheme ⟶ (AlgebraicSpace.extendBase g F).functorOfPoints :=
    (extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas
  let isKernelPair : IsKernelPair atlas (yoneda.map relation.t) (yoneda.map relation.s) :=
    extendBase_isKernelPair g P
  { U := scheme
    R := relation
    atlas := atlas
    isEtaleEquivalence :=
      { isEquivalenceRelation :=
          (equivalenceRelationOfYonedaKernelPair isKernelPair).isEquivalenceRelation
        etale_t := by
          change Etale (P.R.viewedOver g).t.left
          simpa only [Scheme.PreRelation.viewedOver, mappedPreRelation_t,
            Over.map_map_left] using P.etale_t
        etale_s := by
          change Etale (P.R.viewedOver g).s.left
          simpa only [Scheme.PreRelation.viewedOver, mappedPreRelation_s,
            Over.map_map_left] using P.etale_s }
    atlas_etale := AlgebraicSpace.extendBasePresheafYonedaMap_etale g P.atlas_etale
    atlas_locallySurjective := extendBaseAtlas_locallySurjective g P
    isKernelPair := isKernelPair }

/-- The presenting scheme of `Presentation.extendBase g P` is `j(P.U)`. -/
@[simp]
theorem extendBase_U {S S' : Scheme.{u}} {F : AlgebraicSpace S} (g : S ⟶ S')
    (P : Presentation F) :
    (P.extendBase g).U = (Over.map g).obj P.U := rfl

/-- The relation of `Presentation.extendBase g P` is `j(P.R)`. -/
@[simp]
theorem extendBase_R {S S' : Scheme.{u}} {F : AlgebraicSpace S} (g : S ⟶ S')
    (P : Presentation F) :
    (P.extendBase g).R = P.R.viewedOver g := rfl

/-- The atlas of `Presentation.extendBase g P` is the transport of `P.atlas` along the
representable identification `h_{j(U)} ≅ j_! h_U`. -/
theorem extendBase_atlas {S S' : Scheme.{u}} {F : AlgebraicSpace S} (g : S ⟶ S')
    (P : Presentation F) :
    (P.extendBase g).atlas =
      (extendBasePresheafYonedaIso g P.U).inv ≫ extendBasePresheafMap g P.atlas := rfl

/-- The point of `R'_S` over two points of `U'_S` with the same image in `j^{-1}F'`: transpose
them along `Over.map g ⊣ Over.pullback g`, apply the original kernel-pair lift of `P`, and
transpose back. -/
def baseChangeKernelPairLift {S S' : Scheme.{u}} {F' : AlgebraicSpace S'} (g : S ⟶ S')
    (P : Presentation F') {V : Over S} (x y : V ⟶ (Over.pullback g).obj P.U)
    (h : ((baseChangePresheafYonedaIso g P.U).inv ≫
      Functor.whiskerLeft (Over.map g).op P.atlas).app (op V) x =
      ((baseChangePresheafYonedaIso g P.U).inv ≫
      Functor.whiskerLeft (Over.map g).op P.atlas).app (op V) y) :
    V ⟶ (Over.pullback g).obj P.R.left :=
  let adj := Over.mapPullbackAdj g
  let x' : (yoneda.obj P.U).obj (op ((Over.map g).obj V)) := (adj.homEquiv V P.U).symm x
  let y' : (yoneda.obj P.U).obj (op ((Over.map g).obj V)) := (adj.homEquiv V P.U).symm y
  have h_atlas : P.atlas.app (op ((Over.map g).obj V)) x' =
      P.atlas.app (op ((Over.map g).obj V)) y' := by
    change P.atlas.app (op ((Over.map g).obj V)) x' =
      P.atlas.app (op ((Over.map g).obj V)) y' at h
    exact h
  let z := AlgebraicSpace.pullbackPoint (P.isKernelPair.app (op ((Over.map g).obj V)))
    x' y' h_atlas
  adj.homEquiv V P.R.left z

/-- Restriction and the representable adjunction preserve the given kernel pair. -/
theorem baseChange_isKernelPair {S S' : Scheme.{u}} {F' : AlgebraicSpace S'}
    (g : S ⟶ S') (P : Presentation F') :
    IsKernelPair ((baseChangePresheafYonedaIso g P.U).inv ≫
      Functor.whiskerLeft (Over.map g).op P.atlas)
      (yoneda.map (P.R.baseChange g).t) (yoneda.map (P.R.baseChange g).s) := by
  let atlas := (baseChangePresheafYonedaIso g P.U).inv ≫
    Functor.whiskerLeft (Over.map g).op P.atlas
  exact
    AlgebraicSpace.isPullback_of_pointLift _ _ _ _ (by
      change yoneda.map (P.R.baseChange g).t ≫ atlas =
        yoneda.map (P.R.baseChange g).s ≫ atlas
      simp only [Scheme.PreRelation.baseChange, mappedPreRelation_t, mappedPreRelation_s]
      ext V z
      change P.atlas.app _ ((Over.mapPullbackAdj g).homEquiv _ P.U |>.symm
          <| z ≫ (Over.pullback g).map P.R.t) =
        P.atlas.app _ ((Over.mapPullbackAdj g).homEquiv _ P.U |>.symm
          <| z ≫ (Over.pullback g).map P.R.s)
      rw [Adjunction.homEquiv_naturality_right_symm,
        Adjunction.homEquiv_naturality_right_symm]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app P.isKernelPair.w _)
        (((Over.mapPullbackAdj g).homEquiv _ P.R.left).symm z))
      (fun V x y h ↦ show V.unop ⟶ (P.R.baseChange g).left from baseChangeKernelPairLift g P x y h)
      (by
        intro V x y h
        change baseChangeKernelPairLift g P x y h ≫ (P.R.baseChange g).t = x
        simp only [Scheme.PreRelation.baseChange, mappedPreRelation_t]
        dsimp only [baseChangeKernelPairLift]
        rw [← Adjunction.homEquiv_naturality_right]
        apply ((Over.mapPullbackAdj g).homEquiv V.unop P.U).symm.injective
        rw [Equiv.symm_apply_apply]
        exact kernelPairPoint_fst (P.isKernelPair.app _) _ _ _)
      (by
        intro V x y h
        change baseChangeKernelPairLift g P x y h ≫ (P.R.baseChange g).s = y
        simp only [Scheme.PreRelation.baseChange, mappedPreRelation_s]
        dsimp only [baseChangeKernelPairLift]
        rw [← Adjunction.homEquiv_naturality_right]
        apply ((Over.mapPullbackAdj g).homEquiv V.unop P.U).symm.injective
        rw [Equiv.symm_apply_apply]
        exact kernelPairPoint_snd (P.isKernelPair.app _) _ _ _)
      (by
        intro V z x y h ht hs
        change z ≫ (P.R.baseChange g).t = x at ht
        change z ≫ (P.R.baseChange g).s = y at hs
        simp only [Scheme.PreRelation.baseChange, mappedPreRelation_t] at ht
        simp only [Scheme.PreRelation.baseChange, mappedPreRelation_s] at hs
        apply ((Over.mapPullbackAdj g).homEquiv V.unop P.R.left).symm.injective
        dsimp only [baseChangeKernelPairLift]
        rw [Equiv.symm_apply_apply]
        apply kernelPairPoint_ext (P.isKernelPair.app _)
        · rw [kernelPairPoint_fst]
          exact ((Over.mapPullbackAdj g).homEquiv_naturality_right_symm z P.R.t).symm.trans
            (congrArg (((Over.mapPullbackAdj g).homEquiv V.unop P.U).symm) ht)
        · rw [kernelPairPoint_snd]
          exact ((Over.mapPullbackAdj g).homEquiv_naturality_right_symm z P.R.s).symm.trans
            (congrArg (((Over.mapPullbackAdj g).homEquiv V.unop P.U).symm) hs))

/-- Pull a presentation back along a morphism of base schemes. -/
def baseChange {S S' : Scheme.{u}} {F' : AlgebraicSpace S'} (g : S ⟶ S')
    (P : Presentation F') : Presentation (AlgebraicSpace.baseChange g F') :=
  let scheme := (Over.pullback g).obj P.U
  let relation := P.R.baseChange g
  let atlas : yoneda.obj scheme ⟶ (AlgebraicSpace.baseChange g F').functorOfPoints :=
    (baseChangePresheafYonedaIso g P.U).inv ≫
      Functor.whiskerLeft (Over.map g).op P.atlas
  let isKernelPair : IsKernelPair atlas (yoneda.map relation.t) (yoneda.map relation.s) :=
    baseChange_isKernelPair g P
  { U := scheme
    R := relation
    atlas := atlas
    isEtaleEquivalence :=
      { isEquivalenceRelation :=
          (equivalenceRelationOfYonedaKernelPair isKernelPair).isEquivalenceRelation
        etale_t := by
          change Etale (P.R.baseChange g).t.left
          simp only [Scheme.PreRelation.baseChange, mappedPreRelation_t]
          exact MorphismProperty.overPullbackMap g P.R.t P.etale_t
        etale_s := by
          change Etale (P.R.baseChange g).s.left
          simp only [Scheme.PreRelation.baseChange, mappedPreRelation_s]
          exact MorphismProperty.overPullbackMap g P.R.s P.etale_s }
    atlas_etale := AlgebraicSpace.baseChangePresheafYonedaMap_etale g P.atlas_etale
    atlas_locallySurjective := by
      letI := P.atlas_locallySurjective
      haveI := Presheaf.isLocallySurjective_whisker
        (Scheme.etaleTopology.over S) (Scheme.etaleTopology.over S') (Over.map g) P.atlas
      exact Presheaf.isLocallySurjective_comp _ _ _
    isKernelPair := isKernelPair }

/-- The presenting scheme of `Presentation.baseChange g P` is `P.U` pulled back to `S`. -/
@[simp]
theorem baseChange_U {S S' : Scheme.{u}} {F' : AlgebraicSpace S'} (g : S ⟶ S')
    (P : Presentation F') :
    (P.baseChange g).U = (Over.pullback g).obj P.U := rfl

/-- The relation of `Presentation.baseChange g P` is `P.R` pulled back to `S`. -/
@[simp]
theorem baseChange_R {S S' : Scheme.{u}} {F' : AlgebraicSpace S'} (g : S ⟶ S')
    (P : Presentation F') :
    (P.baseChange g).R = P.R.baseChange g := rfl

/-- The atlas of `Presentation.baseChange g P` is the restriction of `P.atlas` along
`Over.map g`, transported by the representable identification. -/
theorem baseChange_atlas {S S' : Scheme.{u}} {F' : AlgebraicSpace S'} (g : S ⟶ S')
    (P : Presentation F') :
    (P.baseChange g).atlas =
      (baseChangePresheafYonedaIso g P.U).inv ≫ Functor.whiskerLeft (Over.map g).op P.atlas := rfl

end AlgebraicGeometry.AlgebraicSpace.Presentation
