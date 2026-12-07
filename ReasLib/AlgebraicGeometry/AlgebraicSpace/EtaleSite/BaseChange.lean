module

public import ReasLib.CategoryTheory.MorphismProperty.Representable.PullbackDiagonal

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.FMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input

/-!
# Geometric base change on étale sites

Pulling back a scheme étale over the target gives an algebraic space étale over the source.
This construction is functorial and continuous.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The identity étale object is terminal, with its actual structural arrows. -/
def spacesEtaleGeometricTerminal (X : AlgebraicSpace S) :
    IsTerminal (spacesEtaleSite.self X) :=
  IsTerminal.ofUniqueHom spacesEtaleSite.homToSelf (by
    intro V g
    apply MorphismProperty.Over.Hom.ext
    have hw := g.w
    change g.left ≫ 𝟙 X = V.hom ≫ 𝟙 X at hw
    change g.left = V.hom
    exact (cancel_mono (𝟙 X)).mp hw)

/-- The spaces site has a terminal object, witnessed by the identity of the base. -/
instance spacesEtaleGeometricHasTerminal (X : AlgebraicSpace S) :
    HasTerminal (spacesEtaleSite X) :=
  (spacesEtaleGeometricTerminal X).hasTerminal

/-- The existing geometric fibre product and its two specified projections. -/
def spacesEtaleGeometricPullbackCone {X : AlgebraicSpace S}
    {U V W : spacesEtaleSite X} (a : U ⟶ W) (b : V ⟶ W) : PullbackCone a b :=
  PullbackCone.mk (SpacesEtaleCover.fst a b) (SpacesEtaleCover.snd a b)
    (SpacesEtaleCover.condition a b)

set_option backward.isDefEq.respectTransparency false in
/-- The universal lift in the spaces site is the actual geometric pullback lift. -/
def spacesEtaleGeometricPullbackIsLimit {X : AlgebraicSpace S}
    {U V W : spacesEtaleSite X} (a : U ⟶ W) (b : V ⟶ W) :
    IsLimit (spacesEtaleGeometricPullbackCone a b) := by
  refine PullbackCone.IsLimit.mk _ (fun c ↦ ?_) ?_ ?_ ?_
  · exact MorphismProperty.Over.homMk
      (pullback.lift c.fst.left c.snd.left (congrArg (fun k ↦ k.left) c.condition))
      (by
        change pullback.lift _ _ _ ≫ (pullback.snd a.left b.left ≫ V.hom) = c.pt.hom
        rw [← Category.assoc, pullback.lift_snd]
        exact c.snd.w)
  · intro c
    exact MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
  · intro c
    exact MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
  · intro c m h₁ h₂
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (congrArg (fun k ↦ k.left) h₁).trans (pullback.lift_fst _ _ _).symm
    · exact (congrArg (fun k ↦ k.left) h₂).trans (pullback.lift_snd _ _ _).symm

/-- Fibre products in the spaces site are witnessed by geometric fibre products. -/
instance spacesEtaleGeometricHasPullbacks (X : AlgebraicSpace S) :
    HasPullbacks (spacesEtaleSite X) := by
  letI {U V W : spacesEtaleSite X} (a : U ⟶ W) (b : V ⟶ W) : HasPullback a b :=
    ⟨⟨⟨spacesEtaleGeometricPullbackCone a b,
      spacesEtaleGeometricPullbackIsLimit a b⟩⟩⟩
  exact hasPullbacks_of_hasLimit_cospan (spacesEtaleSite X)

/-- Finite cones can be assembled from the actual terminal object and fibre products. -/
instance spacesEtaleGeometricHasFiniteLimits (X : AlgebraicSpace S) :
    HasFiniteLimits (spacesEtaleSite X) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion into the full slice preserves the terminal object and the
specified geometric fibre products, hence all finite limits. -/
theorem spacesEtaleGeometricForget_preservesFiniteLimits (X : AlgebraicSpace S) :
    PreservesFiniteLimits (MorphismProperty.Over.forget (@Etale S) ⊤ X) := by
  let F := MorphismProperty.Over.forget (@Etale S) ⊤ X
  letI : PreservesLimit (Functor.empty.{0} (spacesEtaleSite X)) F := by
    apply preservesLimit_of_preserves_limit_cone (spacesEtaleGeometricTerminal X)
    refine (isLimitMapConeEmptyConeEquiv F (spacesEtaleSite.self X)).symm ?_
    exact CategoryTheory.Over.mkIdTerminal
  letI : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  letI {U V W : spacesEtaleSite X} (a : U ⟶ W) (b : V ⟶ W) :
      PreservesLimit (cospan a b) F := by
    apply preservesLimit_of_preserves_limit_cone (spacesEtaleGeometricPullbackIsLimit a b)
    apply isLimitOfReflects (CategoryTheory.Over.forget X)
    change IsLimit ((F ⋙ CategoryTheory.Over.forget X).mapCone
      (spacesEtaleGeometricPullbackCone a b))
    refine (PullbackCone.isLimitMapConeEquiv (spacesEtaleGeometricPullbackCone a b)
      (F ⋙ CategoryTheory.Over.forget X)).symm ?_
    exact IsLimit.ofIsoLimit (pullback.isLimit a.left b.left)
      (PullbackCone.ext (Iso.refl _) (by rfl) (by rfl))
  letI : PreservesLimitsOfShape WalkingCospan F := {
    preservesLimit := fun {K} ↦ preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm }
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks F

set_option backward.isDefEq.respectTransparency false in
/-- Base change in the full slice is a right adjoint. The fully faithful
étale-slice inclusion reflects its finite limit comparisons, using the actual
geometric terminal object and fibre products proved above. -/
theorem spacesEtaleGeometricPullback_preservesFiniteLimits
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    PreservesFiniteLimits (spacesEtalePullback f) := by
  let F := MorphismProperty.Over.forget (@Etale S) ⊤ X
  let G := MorphismProperty.Over.forget (@Etale S) ⊤ Y
  letI : PreservesFiniteLimits G := spacesEtaleGeometricForget_preservesFiniteLimits Y
  let e : spacesEtalePullback f ⋙ F ≅ G ⋙ CategoryTheory.Over.pullback f :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro U V g; rfl)
  letI : PreservesFiniteLimits (spacesEtalePullback f ⋙ F) :=
    preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves (spacesEtalePullback f) F

/-- Functor-of-points pullbacks exist in the presheaf category on schemes over `S`. -/
instance : HasPullbacks ((Over S)ᵒᵖ ⥤ Type u) := inferInstance

/-- A morphism of algebraic spaces, viewed as a natural transformation of functors of points. -/
def homFunctor {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    X.functorOfPoints ⟶ Y.functorOfPoints :=
  f

/-- The functor of points of the fibre product of `X` with a scheme étale over `Y`. -/
def etaleBaseChangeFunctorOfPoints {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) : (Over S)ᵒᵖ ⥤ Type u :=
  pullback (homFunctor f) (homFunctor V.hom)

/-- The scheme atlas obtained by pulling the chosen source atlas back along an étale target chart. -/
abbrev etaleBaseChangeAtlasScheme {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) : Over S :=
  (Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)).pullback
    (AtlasInput.map X ≫ homFunctor f)

set_option backward.isDefEq.respectTransparency false in
/-- Pull the stored source atlas back along the represented target chart. -/
def etaleBaseChangeAtlasMap {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    yoneda.obj (etaleBaseChangeAtlasScheme f V) ⟶ etaleBaseChangeFunctorOfPoints f V := by
  let p : yoneda.obj (AtlasInput.scheme X) ⟶ X.functorOfPoints := AtlasInput.map X
  let r := Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)
  change yoneda.obj (r.pullback (p ≫ homFunctor f)) ⟶ etaleBaseChangeFunctorOfPoints f V
  exact (IsPullback.of_hasPullback (homFunctor f) (homFunctor V.hom)).flip.lift
    (r.fst (p ≫ homFunctor f)) (yoneda.map (r.snd (p ≫ homFunctor f)) ≫ p)
    ((r.w (p ≫ homFunctor f)).trans (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The atlas square is the actual base change of the source atlas. -/
theorem etaleBaseChangeAtlas_isPullback {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    let p := AtlasInput.map X
    let r := Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)
    IsPullback (etaleBaseChangeAtlasMap f V) (yoneda.map (r.snd (p ≫ homFunctor f)))
      (Limits.pullback.fst (homFunctor f) (homFunctor V.hom)) p := by
  dsimp only [etaleBaseChangeAtlasMap]
  exact IsPullback.of_right'
    ((Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)).isPullback
      (AtlasInput.map X ≫ homFunctor f))
    (IsPullback.of_hasPullback (homFunctor f) (homFunctor V.hom)).flip

/-- The specified atlas map is representably étale by base change of the input atlas. -/
theorem etaleBaseChangeAtlas_etale {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (etaleBaseChangeAtlasMap f V) := by
  -- Local instance justification (proof-local temporary data): apply relative base-change stability to the atlas pullback square in this proof.
  letI := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda) (MorphismProperty.over (X := S)
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}))
  exact MorphismProperty.of_isPullback (etaleBaseChangeAtlas_isPullback f V).flip
    (AtlasInput.representableEtale X)

set_option backward.isDefEq.respectTransparency false in
/-- The specified atlas map is locally surjective by base change of the input atlas. -/
theorem etaleBaseChangeAtlas_surjective {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (etaleBaseChangeAtlasMap f V) := by
  let p := AtlasInput.map X
  have hp := AtlasInput.locallySurjective X
  have sq := (etaleBaseChangeAtlas_isPullback f V).flip
  constructor
  intro T x
  refine (Scheme.etaleTopology.over S).superset_covering ?_
    (hp.imageSieve_mem ((pullback.fst (homFunctor f) (homFunctor V.hom)).app (op T) x))
  intro W g hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback
    (sq.map ((evaluation _ _).obj (op W))) a
    ((etaleBaseChangeFunctorOfPoints f V).map g.op x)
    (by change p.app _ a = (pullback.fst (homFunctor f) (homFunctor V.hom)).app _
          ((etaleBaseChangeFunctorOfPoints f V).map g.op x)
        rw [ha]
        exact ((pullback.fst (homFunctor f) (homFunctor V.hom)).naturality_apply g.op x).symm)
  exact ⟨z, hz⟩

/-- The functor-of-points fibre product is a sheaf for the fppf topology over the base. -/
theorem etaleBaseChange_isSheaf {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (etaleBaseChangeFunctorOfPoints f V) := by
  apply ObjectProperty.prop_limit (Presheaf.IsSheaf (Scheme.fppfTopology.over S))
    (cospan (homFunctor f) (homFunctor V.hom))
  rintro (_ | ⟨_ | _⟩)
  · exact Y.isSheaf
  · exact X.isSheaf
  · exact ofOver_isSheaf V.left

/-- The fiber product carries the explicitly pulled-back atlas and represented diagonal. -/
def etaleBaseChangeSpace {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    AlgebraicSpace S :=
  ofFunctor (etaleBaseChangeFunctorOfPoints f V) (etaleBaseChange_isSheaf f V)
    (CategoryTheory.Functor.relativelyRepresentable.PullbackDiagonal.diagonal (homFunctor f) (homFunctor V.hom)
      X.representableDiagonal (ofOver_representableDiagonal V.left) Y.representableDiagonal)
    ⟨etaleBaseChangeAtlasScheme f V, etaleBaseChangeAtlasMap f V,
      etaleBaseChangeAtlas_etale f V, etaleBaseChangeAtlas_surjective f V⟩

/-- The first projection of the functor-of-points fibre product. -/
def etaleBaseChangeFst {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    etaleBaseChangeFunctorOfPoints f V ⟶ X.functorOfPoints :=
  pullback.fst (homFunctor f) (homFunctor V.hom)

/-- The second projection of the functor-of-points fibre product. -/
def etaleBaseChangeSndNat {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    etaleBaseChangeFunctorOfPoints f V ⟶ (ofOver V.left).functorOfPoints :=
  pullback.snd (homFunctor f) (homFunctor V.hom)

/-- The projection `X ×_Y V ⟶ X`. -/
def etaleBaseChangeHom {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    etaleBaseChangeSpace f V ⟶ X :=
  etaleBaseChangeFst f V

/-- The projection `X ×_Y V ⟶ V`. -/
def etaleBaseChangeSnd {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    etaleBaseChangeSpace f V ⟶ ofOver V.left :=
  etaleBaseChangeSndNat f V

set_option backward.isDefEq.respectTransparency false in
/-- Base change of an étale morphism of a scheme along a morphism of algebraic spaces is étale. -/
instance etaleBaseChangeHom_isEtale {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) : Etale (etaleBaseChangeHom f V) := by
  letI := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda) (MorphismProperty.over (X := S)
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}))
  have hv : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (homFunctor V.hom) := by
    simpa only [homFunctor, Category.id_comp] using
      V.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.left)
  have hf : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (etaleBaseChangeHom f V) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (homFunctor f) (homFunctor V.hom)).flip hv
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition :=
    ⟨fun a b ha hb => (inferInstance : MorphismProperty.IsMultiplicative
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u})).comp_mem
        a.left b.left ha hb⟩
  letI := MorphismProperty.relative_isStableUnderComposition
    (F := yoneda) (MorphismProperty.over (X := S)
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}))
  exact ⟨fun φ hφ => MorphismProperty.comp_mem _ _ _ hφ hf⟩

/-- `X ×_Y V` as an object of the étale site of algebraic spaces over `X`. -/
def etaleBaseChangeObj {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    spacesEtaleSite X :=
  MorphismProperty.Over.mk ⊤ (etaleBaseChangeHom f V) inferInstance

/-- The functor-of-points map `X ×_Y V' ⟶ X ×_Y V` induced by a morphism `V' ⟶ V`. -/
def etaleBaseChangeMapNat {X Y : AlgebraicSpace S} (f : X ⟶ Y) {V V' : smallEtaleSite Y}
    (h : V' ⟶ V) :
    etaleBaseChangeFunctorOfPoints f V' ⟶ etaleBaseChangeFunctorOfPoints f V :=
  pullback.map (homFunctor f) (homFunctor V'.hom) (homFunctor f) (homFunctor V.hom)
    (𝟙 X.functorOfPoints) (homFunctor (ofOverMap h.left)) (𝟙 Y.functorOfPoints)
    (by simp only [Category.comp_id, Category.id_comp]) (by
      have hw := h.w
      change ofOverMap h.left ≫ V.hom = V'.hom ≫ 𝟙 _ at hw
      exact hw.symm)

/-- A morphism of schemes étale over `Y` induces a morphism of fibre products over `X`. -/
def etaleBaseChangeMap {X Y : AlgebraicSpace S} (f : X ⟶ Y) {V V' : smallEtaleSite Y}
    (h : V' ⟶ V) : etaleBaseChangeObj f V' ⟶ etaleBaseChangeObj f V :=
  MorphismProperty.Over.homMk (etaleBaseChangeMapNat f h) (by
    change etaleBaseChangeMapNat f h ≫ pullback.fst (homFunctor f) (homFunctor V.hom) =
      pullback.fst (homFunctor f) (homFunctor V'.hom)
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
/-- Fibre-product maps preserve identity morphisms of étale schemes. -/
theorem etaleBaseChangeMap_id {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) : etaleBaseChangeMap f (𝟙 V) = 𝟙 (etaleBaseChangeObj f V) := by
  apply MorphismProperty.Over.Hom.ext
  change etaleBaseChangeMapNat f (𝟙 V) = 𝟙 _
  change pullback.map (homFunctor f) (homFunctor V.hom) (homFunctor f) (homFunctor V.hom)
    (𝟙 _) (yoneda.map (𝟙 V.left)) (𝟙 _) (by simp) (by
      rw [CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm) = 𝟙 _
  simpa only [CategoryTheory.Functor.map_id] using!
    (pullback.map_id (f := homFunctor f) (g := homFunctor V.hom))

set_option backward.isDefEq.respectTransparency false in
/-- Fibre-product maps preserve composition of morphisms of étale schemes. -/
theorem etaleBaseChangeMap_comp {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {U V W : smallEtaleSite Y} (a : U ⟶ V) (b : V ⟶ W) :
    etaleBaseChangeMap f (a ≫ b) = etaleBaseChangeMap f a ≫ etaleBaseChangeMap f b := by
  apply MorphismProperty.Over.Hom.ext
  change etaleBaseChangeMapNat f (a ≫ b) = etaleBaseChangeMapNat f a ≫ etaleBaseChangeMapNat f b
  simp only [etaleBaseChangeMapNat, homFunctor, ofOverMap, MorphismProperty.Comma.comp_left,
    Functor.map_comp]
  simpa only [Category.comp_id] using!
    (pullback.map_comp (f := homFunctor f) (g := homFunctor U.hom)
      (f' := homFunctor f) (g' := homFunctor V.hom)
      (f'' := homFunctor f) (g'' := homFunctor W.hom)
      (𝟙 _) (𝟙 _) (yoneda.map a.left) (yoneda.map b.left) (𝟙 _) (𝟙 _)
      (by simp) (by
        have hw := a.w
        change ofOverMap a.left ≫ V.hom = U.hom ≫ 𝟙 _ at hw
        exact hw.symm) (by simp) (by
        have hw := b.w
        change ofOverMap b.left ≫ W.hom = V.hom ≫ 𝟙 _ at hw
        exact hw.symm)).symm

/-- Functoriality of `X ×_Y V` in the scheme étale over `Y`. -/
def etaleBaseChange {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    smallEtaleSite Y ⥤ spacesEtaleSite X where
  obj := etaleBaseChangeObj f
  map h := etaleBaseChangeMap f h
  map_id := etaleBaseChangeMap_id f
  map_comp := etaleBaseChangeMap_comp f

/-- The object map of `etaleBaseChange f` is the fibre product `X ×_Y V`. -/
theorem etaleBaseChange_obj {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    (etaleBaseChange f).obj V = etaleBaseChangeObj f V :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified projections exhibit the constructed space as the fibre product. -/
theorem etaleBaseChange_isPullback {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    IsPullback (etaleBaseChangeHom f V) (etaleBaseChangeSnd f V) f V.hom := by
  let fp := homFunctor f
  let gp := homFunctor V.hom
  let w : etaleBaseChangeHom f V ≫ f = etaleBaseChangeSnd f V ≫ V.hom :=
    pullback.condition (f := fp) (g := gp)
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c => (pullback.lift (C := (Over S)ᵒᵖ ⥤ Type u) (f := fp) (g := gp) (c.fst : c.pt.functorOfPoints ⟶ X.functorOfPoints)
      (c.snd : c.pt.functorOfPoints ⟶ (ofOver V.left).functorOfPoints) c.condition :
        c.pt ⟶ etaleBaseChangeSpace f V))
    (fun c => pullback.lift_fst (f := fp) (g := gp) _ _ _)
    (fun c => pullback.lift_snd (f := fp) (g := gp) _ _ _)
    (fun c m hm₁ hm₂ => pullback.hom_ext (f := fp) (g := gp)
      (hm₁.trans (pullback.lift_fst (f := fp) (g := gp) _ _ _).symm)
      (hm₂.trans (pullback.lift_snd (f := fp) (g := gp) _ _ _).symm)))

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with base change on the spaces site, using the unique isomorphism
of the two specified pullback cones. -/
def etaleBaseChangeIso {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    etaleBaseChange f ≅ smallEtaleToSpaces Y ⋙ spacesEtalePullback f :=
  NatIso.ofComponents (fun V => by
    let square := (etaleBaseChange_isPullback f V).flip
    letI : HasPullback V.hom f :=
      HasLimit.mk { cone := square.cone, isLimit := square.isLimit }
    exact MorphismProperty.Over.isoMk square.isoPullback
      (by exact square.isoPullback_hom_snd)) (by
    intro U V h
    apply MorphismProperty.Over.Hom.ext
    change (etaleBaseChangeMap f h).left ≫
        (etaleBaseChange_isPullback f V).flip.isoPullback.hom =
      (etaleBaseChange_isPullback f U).flip.isoPullback.hom ≫
        ((spacesEtalePullback f).map ((smallEtaleToSpaces Y).map h)).left
    apply pullback.hom_ext
    · calc
        _ = (etaleBaseChangeMap f h).left ≫ etaleBaseChangeSnd f V := by
          rw [Category.assoc, IsPullback.isoPullback_hom_fst]
        _ = etaleBaseChangeSnd f U ≫ ofOverMap h.left :=
          pullback.lift_snd (f := homFunctor f) (g := homFunctor V.hom) _ _ _
        _ = ((etaleBaseChange_isPullback f U).flip.isoPullback.hom ≫
            pullback.fst U.hom f) ≫ ofOverMap h.left := by
          rw [IsPullback.isoPullback_hom_fst]
        _ = _ :=
          (Category.assoc _ _ _).trans
            ((congrArg (fun k : pullback U.hom f ⟶ ofOver V.left =>
              (etaleBaseChange_isPullback f U).flip.isoPullback.hom ≫ k)
              (pullback.lift_fst (f := V.hom) (g := f) _ _ _).symm).trans
                (Category.assoc _ _ _).symm)
    · calc
        _ = (etaleBaseChangeMap f h).left ≫ etaleBaseChangeHom f V := by
          rw [Category.assoc, IsPullback.isoPullback_hom_snd]
        _ = etaleBaseChangeHom f U :=
          (pullback.lift_fst (f := homFunctor f) (g := homFunctor V.hom) _ _ _).trans
            (Category.comp_id _)
        _ = (etaleBaseChange_isPullback f U).flip.isoPullback.hom ≫
            pullback.snd U.hom f :=
          (etaleBaseChange_isPullback f U).flip.isoPullback_hom_snd.symm
        _ = _ :=
          (congrArg (fun k : pullback U.hom f ⟶ X =>
            (etaleBaseChange_isPullback f U).flip.isoPullback.hom ≫ k)
            (pullback.lift_snd (f := V.hom) (g := f) _ _ _).symm).trans
              (Category.assoc _ _ _).symm)

/-- Pullback of étale objects along `f` is continuous for the small étale topology of `Y` and the
spaces étale topology of `X`. -/
instance etaleBaseChange_isContinuous {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (etaleBaseChange f).IsContinuous (smallEtaleTopology Y) (spacesEtaleTopology X) := by
  letI := Functor.isContinuous_comp (smallEtaleToSpaces Y) (spacesEtalePullback f)
    (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  exact Functor.isContinuous_of_iso (etaleBaseChangeIso f).symm _ _

/-- Inverse image along geometric base change preserves finite limits. The chart
restriction is an equivalence; the other factor is inverse image on the spaces site. -/
instance etaleBaseChange_sheafPullback_preservesFiniteLimits {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    PreservesFiniteLimits
      ((etaleBaseChange f).sheafPullback (Type (u + 1))
        (smallEtaleTopology Y) (spacesEtaleTopology X)) := by
  let i := smallEtaleToSpaces Y
  let b := spacesEtalePullback f
  let ai := i.sheafAdjunctionContinuous (Type (u + 1))
    (smallEtaleTopology Y) (spacesEtaleTopology Y)
  let ab := b.sheafAdjunctionContinuous (Type (u + 1))
    (spacesEtaleTopology Y) (spacesEtaleTopology X)
  letI := Functor.isContinuous_comp i b
    (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X)
  letI : (i.sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology Y) (spacesEtaleTopology Y)).IsEquivalence :=
    (smallEtalePresentationEquivalence Y).isEquivalence_inverse
  letI := ai.isEquivalence_left_of_isEquivalence_right
  let eR := Functor.sheafPushforwardContinuousComp i b (Type (u + 1))
      (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X) ≪≫
    Functor.sheafPushforwardContinuousIso (etaleBaseChangeIso f).symm (Type (u + 1))
      (smallEtaleTopology Y) (spacesEtaleTopology X)
  let e := Adjunction.leftAdjointUniq
    ((etaleBaseChange f).sheafAdjunctionContinuous (Type (u + 1))
      (smallEtaleTopology Y) (spacesEtaleTopology X))
    ((ai.comp ab).ofNatIsoRight eR)
  exact preservesFiniteLimits_of_natIso e.symm

/-- Evaluation at the free generator identifies the underlying set of a ring with
maps from the free ring on one generator. This works for sites of any size. -/
private theorem hasSheafCompose_ringForget {C : Type v} [Category.{w} C]
    (J : GrothendieckTopology C) : J.HasSheafCompose (forget RingCat.{u}) := by
  let R₀ := RingCat.of (FreeRing PUnit.{u + 1})
  let e : coyoneda.obj (op R₀) ≅ forget RingCat.{u} :=
    NatIso.ofComponents (fun R => {
      hom := TypeCat.ofHom (fun f => f.hom (FreeRing.of PUnit.unit))
      inv := TypeCat.ofHom (fun x => RingCat.ofHom (FreeRing.lift (fun _ => x)))
      hom_inv_id := by
        ext f
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro x
        cases x
        exact FreeRing.lift_of _ _
      inv_hom_id := by
        ext x
        exact FreeRing.lift_of _ _ }) (by
      intro R R' f
      ext g
      rfl)
  constructor
  intro P hP
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  exact Presieve.isSheaf_iso J (Functor.isoWhiskerLeft P e) (hP R₀)

/-- Ring-valued sheaves on the small étale site of an algebraic space compose with the forgetful
functor to types. -/
instance smallEtaleTopology_hasSheafCompose_forget_ringCat (X : AlgebraicSpace S) :
    (smallEtaleTopology X).HasSheafCompose (forget RingCat.{u}) :=
  hasSheafCompose_ringForget _

/-- Ring-valued sheaves on the étale site of algebraic spaces over `X` compose with the forgetful
functor to types. -/
instance spacesEtaleTopology_hasSheafCompose_forget_ringCat (X : AlgebraicSpace S) :
    (spacesEtaleTopology X).HasSheafCompose (forget RingCat.{u}) :=
  hasSheafCompose_ringForget _

end AlgebraicGeometry.AlgebraicSpace
