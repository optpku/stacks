module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AtlasCoequalizer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Unramified
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleQuotient
import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientPresheaf.Desc
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Descent
import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSurjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective.BaseChange

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RepresentablePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.IntegralFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism.Representable
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.TopologicalInvariance
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# Full faithfulness and scheme atlas descent on spaces-étale objects

The first paragraph of Stacks, Tag 05ZH, uses the equalizer of two maps into
an étale object. It is the pullback of the open relative diagonal. If the
maps agree after a surjective base change, this equalizer is surjective and
hence contains the whole source. No integrality or universal injectivity is
needed for this part of the argument.

For fullness we descend the open graph by its image on points. We use only
its openness, without a separatedness hypothesis. The construction is then
applied on an étale scheme atlas; equality on the kernel pair follows from
faithfulness, and the existing atlas coequalizer glues the local morphism.

The final results descend a scheme atlas and its kernel pair using scheme
topological invariance, with comparisons to the actual spaces-étale pullback.
All existential witnesses are eliminated within Prop.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

set_option backward.isDefEq.respectTransparency false in
theorem nativeSquareOfPresheaf
    {S : Scheme.{u}} {P A B C : AlgebraicSpace S}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) a b f g) :
    IsPullback a b f g := by
  let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    { obj := fun X ↦ X.functorOfPoints, map := fun h ↦ h }
  letI : F.Full := ⟨fun h ↦ ⟨h, rfl⟩⟩
  letI : F.Faithful := ⟨fun h ↦ h⟩
  exact sq.of_map F sq.w

namespace EtalePullbackDescent

/-- Étale scheme morphisms give étale morphisms of represented spaces. -/
theorem etale_ofOverMap {S : Scheme.{u}} {T U : Over S} (g : T ⟶ U)
    [AlgebraicGeometry.Etale g.left] : Etale (ofOverMap g) := by
  apply (SmallEtale.etale_iff (ofOverMap g)).mpr
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderBaseChange :=
    { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
        (P := @AlgebraicGeometry.Etale) (sq.map (Over.forget S)) h }
  exact MorphismProperty.relative_map_iff.mpr (show AlgebraicGeometry.Etale g.left from inferInstance)

/-- Morphisms of spaces agree if they agree on an étale-locally surjective atlas. -/
theorem atlas_hom_ext {S : Scheme.{u}} {X Y : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ X)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (hp : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (g h : X ⟶ Y) (w : p ≫ g = p ≫ h) : g = h := by
  obtain ⟨hc⟩ := isCoequalizer p he hp
  have hw : sheafHom p ≫ toSmallSheafMap g = sheafHom p ≫ toSmallSheafMap h :=
    Sheaf.hom_ext w
  have hg : toSmallSheafMap g = toSmallSheafMap h := Cofork.IsColimit.hom_ext hc hw
  exact congrArg (fun z : toSmallSheaf X ⟶ toSmallSheaf Y ↦ z.hom) hg

/-- The atlas-kernel-pair coequalizer glues a compatible morphism. -/
theorem exists_desc_atlas {S : Scheme.{u}} {X Y : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ X)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (hp : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (d : ofOver T ⟶ Y)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) :
    ∃ g : X ⟶ Y, p ≫ g = d := by
  obtain ⟨hc⟩ := isCoequalizer p he hp
  have hw : (Scheme.fppfTopology.over S).yoneda.map (kernelPair p he.rep).t ≫ sheafHom d =
      (Scheme.fppfTopology.over S).yoneda.map (kernelPair p he.rep).s ≫ sheafHom d :=
    Sheaf.hom_ext w
  let g := Cofork.IsColimit.desc hc (sheafHom d) hw
  refine ⟨g.hom, ?_⟩
  exact congrArg (fun z ↦ z.hom) (Cofork.IsColimit.π_desc' hc (sheafHom d) hw)

set_option backward.isDefEq.respectTransparency false in
/-- The naturality square of the base-change projection is cartesian. -/
theorem map_isPullback {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {U V : spacesEtaleSite Y} (g : U ⟶ V) :
    IsPullback ((spacesEtalePullback f).map g).left (pullback.fst U.hom f)
      (pullback.fst V.hom f) g.left := by
  have hf : ((spacesEtalePullback f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left := by
    simp only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left, pullback.lift_fst]
  have hs : ((spacesEtalePullback f).map g).left ≫ pullback.snd V.hom f =
      pullback.snd U.hom f := by
    simp only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left, pullback.lift_snd]
  apply IsPullback.of_right (h₁₂ := pullback.snd V.hom f)
    (h₂₂ := V.hom) ?_ hf (IsPullback.of_hasPullback V.hom f).flip
  have hw : g.left ≫ V.hom = U.hom := g.w
  rw [hs, hw]
  exact (IsPullback.of_hasPullback U.hom f).flip


set_option backward.isDefEq.respectTransparency false in
/-- Maps into an unramified object over a common base can be compared after
precomposition with a morphism surjective on points. The equalizer is the
pullback of the open relative diagonal (Stacks, Tag 05ZH). -/
theorem hom_ext_of_surjective {S : Scheme.{u}} {T U V Y : AlgebraicSpace S}
    (p : V ⟶ Y) [Unramified p] (q : T ⟶ U) [Surjective q]
    (g h : U ⟶ V) (w : g ≫ p = h ≫ p) (eq : q ≫ g = q ≫ h) : g = h := by
  let a : U ⟶ pullback p p := pullback.lift g h w
  let d : V ⟶ pullback p p := pullback.diagonal p
  let e : pullback a d ⟶ U := pullback.fst a d
  have he : IsOpenImmersion e :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion S)
      (IsPullback.of_hasPullback a d).flip (inferInstance : IsOpenImmersion d)
  letI := he
  have heq : e ≫ g = e ≫ h := by
    have hfst := congrArg (fun k ↦ k ≫ pullback.fst p p) (pullback.condition (f := a) (g := d))
    have hsnd := congrArg (fun k ↦ k ≫ pullback.snd p p) (pullback.condition (f := a) (g := d))
    simp only [a, d, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at hfst hsnd
    exact hfst.trans hsnd.symm
  let k : T ⟶ pullback a d := pullback.lift q (q ≫ g) (by
    apply pullback.hom_ext
    · simp only [a, d, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · simpa [a, d, Category.assoc] using eq.symm)
  have hk : k ≫ e = q := pullback.lift_fst _ _ _
  have hrange : Set.range (Points.map (𝟙 U)) ⊆ Set.range (Points.map e) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := (Surjective.spec q) x
    refine ⟨Points.map k t, ?_⟩
    rw [← Points.map_comp, hk, ht, Points.map_id]
  obtain ⟨s, hs⟩ := (IsOpenImmersion.exists_lift_iff_range_subset e (𝟙 U)).mpr hrange
  calc
    g = s ≫ e ≫ g := by rw [← Category.assoc, hs, Category.id_comp]
    _ = s ≫ e ≫ h := by rw [heq]
    _ = h := by rw [← Category.assoc, hs, Category.id_comp]

end EtalePullbackDescent

set_option backward.isDefEq.respectTransparency false in
/-- Equality of morphisms in the spaces-étale site is reflected by a surjective
base change, using the étale equalizer open immersion. -/
theorem spacesEtalePullback_reflects_equalizer
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Surjective f] {U V : spacesEtaleSite Y} (g h : U ⟶ V)
    (w : (spacesEtalePullback f).map g = (spacesEtalePullback f).map h) :
    g = h := by
  letI : Etale V.hom := V.prop
  let q : pullback U.hom f ⟶ U.left := pullback.fst U.hom f
  letI : Surjective q := ⟨fun u ↦ by
    obtain ⟨x, hx⟩ := Surjective.spec f (Points.map U.hom u)
    obtain ⟨t, ht, _⟩ := Points.exists_of_map_eq
      (IsPullback.of_hasPullback U.hom f) u x hx.symm
    exact ⟨t, ht⟩⟩
  apply MorphismProperty.Over.Hom.ext
  apply EtalePullbackDescent.hom_ext_of_surjective V.hom q g.left h.left
    (g.w.trans h.w.symm)
  have hw := congrArg (fun k ↦ k.left ≫ pullback.fst V.hom f) w
  simpa only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left,
    pullback.lift_fst] using hw

/-- A surjective base change is faithful on spaces-étale objects. This stronger
form isolates the assumption used by the equalizer argument. -/
theorem spacesEtalePullback_faithful_of_surjective
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Surjective f] :
    (spacesEtalePullback f).Faithful where
  map_injective := by
    intro U V g h w
    exact spacesEtalePullback_reflects_equalizer f g h w

/-- Base change along an integral, universally injective, surjective morphism
is faithful on the spaces-étale site. -/
theorem spacesEtalePullback_faithful
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).Faithful :=
  spacesEtalePullback_faithful_of_surjective f

namespace EtalePullbackDescent

/-- The point map of an integral, universally injective, surjective morphism
is open: a closed bijection sends complements to complements. This proof
uses no choice of an inverse homeomorphism. -/
theorem isOpenMap_of_integral {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    IsOpenMap (Points.map f) := by
  intro W hW
  have hcompl : Points.map f '' W = (Points.map f '' Wᶜ)ᶜ := by
    classical
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
      have he : z = x := UniversallyInjective.map_injective hzx
      exact hz (he.symm ▸ hx)
    · intro hy
      obtain ⟨x, rfl⟩ := Surjective.spec f y
      refine ⟨x, ?_, rfl⟩
      by_contra hx
      exact hy ⟨x, hx, rfl⟩
  rw [hcompl]
  exact ((inferInstance : Closed f).isClosedMap _ hW.isClosed_compl).isOpen_compl

set_option backward.isDefEq.respectTransparency false in
/-- Descend an open subspace along an integral, universally injective,
surjective morphism by taking its image on points. The descended object is
the actual open subfunctor `OpenSubspace.fromOpens`; its pullback has exactly
the original open image. -/
theorem exists_open_image {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (i : Z ⟶ X) [IsOpenImmersion i] :
    ∃ (G : AlgebraicSpace S) (j : G ⟶ Y), IsOpenImmersion j ∧
      Set.range (Points.map (pullback.fst f j)) = Set.range (Points.map i) := by
  let W : TopologicalSpace.Opens (Points Y) :=
    ⟨Points.map f '' Set.range (Points.map i),
      isOpenMap_of_integral f _ (OpenSubspace.isOpen_pointsSet (OpenSubspace.ofι i))⟩
  let G := OpenSubspace.fromOpens W
  have hG : Set.range (Points.map G.ι) = Points.map f '' Set.range (Points.map i) :=
    OpenSubspace.fromOpens_pointsSet W
  refine ⟨G.X, G.ι, G.isOpenImmersion, ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have ht : Points.map f (Points.map (pullback.fst f G.ι) t) ∈
        Set.range (Points.map G.ι) := by
      rw [← Points.map_comp, pullback.condition, Points.map_comp]
      exact ⟨_, rfl⟩
    rw [hG] at ht
    obtain ⟨z, hz, he⟩ := ht
    exact (UniversallyInjective.map_injective he) ▸ hz
  · intro hx
    have hfx : Points.map f x ∈ Set.range (Points.map G.ι) := by
      rw [hG]
      exact ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := hfx
    obtain ⟨t, ht, _⟩ := Points.exists_of_map_eq
      (IsPullback.of_hasPullback f G.ι) x g hg.symm
    exact ⟨t, ht⟩

set_option backward.isDefEq.respectTransparency false in
/-- An unramified morphism is monic if its pullback along a surjective
morphism is monic. Equality on the pullback descends by the open equalizer
argument, so no inverse of the base-change map is selected. -/
theorem mono_of_surjective_baseChange {S : Scheme.{u}} {Q A G U : AlgebraicSpace S}
    {t : Q ⟶ A} {q : Q ⟶ G} {a : A ⟶ U} {p : G ⟶ U}
    (sq : IsPullback t q a p) [Surjective a] [Unramified p] [Mono t] : Mono p := by
  constructor
  intro T g h w
  let e : pullback (g ≫ p) a ⟶ T := pullback.fst (g ≫ p) a
  let k : pullback (g ≫ p) a ⟶ A := pullback.snd (g ≫ p) a
  letI : Surjective e := Surjective.of_isPullback
    (IsPullback.of_hasPullback (g ≫ p) a).flip (inferInstance : Surjective a)
  apply hom_ext_of_surjective p e g h w
  have wg : k ≫ a = (e ≫ g) ≫ p := by
    simpa only [Category.assoc] using
      (pullback.condition (f := g ≫ p) (g := a)).symm
  have wh : k ≫ a = (e ≫ h) ≫ p := by
    simpa only [Category.assoc, w] using wg
  let lg := sq.lift k (e ≫ g) wg
  let lh := sq.lift k (e ≫ h) wh
  have heq : lg = lh := (cancel_mono t).mp
    ((sq.lift_fst _ _ _).trans (sq.lift_fst _ _ _).symm)
  calc
    e ≫ g = lg ≫ q := (sq.lift_snd _ _ _).symm
    _ = lh ≫ q := by rw [heq]
    _ = e ≫ h := sq.lift_snd _ _ _

end EtalePullbackDescent

set_option backward.isDefEq.respectTransparency false in
/-- Descend a morphism by descending its open graph, as in Stacks, Tag 05ZH.
The open image is the concrete open subfunctor on the image of points. Its
projection becomes an isomorphism after base change; universal injectivity
and surjectivity then make the projection an open immersion covering the
whole source. All witnesses are eliminated inside this proposition. -/
theorem EtalePullbackDescent.descends_open_graph
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {U V : spacesEtaleSite Y}
    (c : (spacesEtalePullback f).obj U ⟶ (spacesEtalePullback f).obj V) :
    ∃ g : U ⟶ V, (spacesEtalePullback f).map g = c := by
  let A := pullback U.hom f
  let P := pullback U.hom V.hom
  let qU : A ⟶ U.left := pullback.fst U.hom f
  let qV : pullback V.hom f ⟶ V.left := pullback.fst V.hom f
  let r : P ⟶ U.left := pullback.fst U.hom V.hom
  let v : P ⟶ V.left := pullback.snd U.hom V.hom
  letI : Etale U.hom := U.prop
  letI : Etale V.hom := V.prop
  letI : Etale r := Etale.pullback_fst U.hom V.prop
  letI : IsIntegralHom qU := isIntegralHom_of_isPullback
    (IsPullback.of_hasPullback U.hom f).flip (inferInstance : IsIntegralHom f)
  letI : UniversallyInjective qU := UniversallyInjective.of_isPullback
    (IsPullback.of_hasPullback U.hom f).flip (inferInstance : UniversallyInjective f)
  letI : Surjective qU := Surjective.of_isPullback
    (IsPullback.of_hasPullback U.hom f).flip (inferInstance : Surjective f)
  have hc : c.left ≫ pullback.snd V.hom f = pullback.snd U.hom f := c.w
  let k : A ⟶ P := pullback.lift qU (c.left ≫ qV) (by
    calc
      qU ≫ U.hom = pullback.snd U.hom f ≫ f := pullback.condition
      _ = c.left ≫ pullback.snd V.hom f ≫ f := by
        simpa only [Category.assoc] using (congrArg (fun z ↦ z ≫ f) hc).symm
      _ = (c.left ≫ qV) ≫ V.hom := by rw [Category.assoc, pullback.condition])
  have hkr : k ≫ r = qU := pullback.lift_fst _ _ _
  have hkv : k ≫ v = c.left ≫ qV := pullback.lift_snd _ _ _
  let i : A ⟶ pullback qU r := pullback.graph qU r k hkr
  let a : pullback qU r ⟶ A := pullback.fst qU r
  let b : pullback qU r ⟶ P := pullback.snd qU r
  have hia : i ≫ a = 𝟙 A := pullback.lift_fst _ _ _
  have hib : i ≫ b = k := pullback.lift_snd _ _ _
  letI : IsOpenImmersion i := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion S) (pullback.graph_isPullback qU r k hkr)
    (inferInstance : IsOpenImmersion (pullback.diagonal r))
  obtain ⟨G, j, hj, hrange⟩ := EtalePullbackDescent.exists_open_image b i
  letI : IsOpenImmersion j := hj
  let Q := pullback b j
  let j' : Q ⟶ pullback qU r := pullback.fst b j
  let q : Q ⟶ G := pullback.snd b j
  let t : Q ⟶ A := j' ≫ a
  let p : G ⟶ U.left := j ≫ r
  letI : Etale p := Etale.etale_comp j r
  letI : IsOpenImmersion j' := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion S) (IsPullback.of_hasPullback b j).flip hj
  obtain ⟨l, hl⟩ := (IsOpenImmersion.exists_lift_iff_range_subset j' i).mpr
    (by rw [hrange])
  obtain ⟨m, hm⟩ := (IsOpenImmersion.exists_lift_iff_range_subset i j').mpr
    (by rw [hrange])
  have hmt : m = t := by
    simpa only [Category.assoc, hia, Category.comp_id] using
      congrArg (fun z ↦ z ≫ a) hm
  have hti : t ≫ i = j' := hmt ▸ hm
  have hlt : l ≫ t = 𝟙 A := by rw [← Category.assoc, hl, hia]
  have htl : t ≫ l = 𝟙 Q := by
    apply (cancel_mono j').mp
    rw [Category.assoc, hl, hti, Category.id_comp]
  letI : Mono t := ⟨fun g h e ↦ by
    have he := congrArg (fun z ↦ z ≫ l) e
    simpa only [Category.assoc, htl, Category.comp_id] using he⟩
  have sq : IsPullback t q qU p :=
    ((IsPullback.of_hasPullback b j).flip.paste_vert
      (IsPullback.of_hasPullback qU r).flip).flip
  letI : Etale t := Etale.of_isPullback sq.flip (inferInstance : Etale p)
  letI : UniversallyInjective t :=
    (Unramified.mono_iff_universallyInjective t).mp inferInstance
  letI : Mono p := EtalePullbackDescent.mono_of_surjective_baseChange sq
  letI : UniversallyInjective p :=
    (Unramified.mono_iff_universallyInjective p).mp inferInstance
  have hlp : (l ≫ q) ≫ p = qU := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hlt, Category.id_comp]
  letI : Surjective p := ⟨fun u ↦ by
    obtain ⟨x, hx⟩ := Surjective.spec qU u
    refine ⟨Points.map (l ≫ q) x, ?_⟩
    rw [← Points.map_comp, hlp, hx]⟩
  letI : IsOpenImmersion p := IsOpenImmersion.of_etale_of_universallyInjective p
  obtain ⟨s, hs⟩ := (IsOpenImmersion.exists_lift_iff_range_subset p (𝟙 U.left)).mpr
    (by
      rintro _ ⟨x, rfl⟩
      rw [Points.map_id]
      exact Surjective.spec p x)
  let u : A ⟶ Q := sq.lift (𝟙 A) (qU ≫ s) (by simp only
    [Category.id_comp, Category.assoc, hs, Category.comp_id])
  have hut : u ≫ t = 𝟙 A := sq.lift_fst _ _ _
  have huq : u ≫ q = qU ≫ s := sq.lift_snd _ _ _
  have hul : u = l := (cancel_mono t).mp (hut.trans hlt.symm)
  have hsj : (qU ≫ s) ≫ j = k := by
    rw [← huq, hul, Category.assoc, ← pullback.condition, ← Category.assoc, hl, hib]
  have hrv : r ≫ U.hom = v ≫ V.hom := pullback.condition
  let g : U ⟶ V := MorphismProperty.Over.homMk (s ≫ j ≫ v) (by
    calc
      (s ≫ j ≫ v) ≫ V.hom = s ≫ j ≫ r ≫ U.hom := by
        simpa only [Category.assoc] using congrArg (fun z ↦ (s ≫ j) ≫ z) hrv.symm
      _ = U.hom := by
        change s ≫ p ≫ U.hom = U.hom
        rw [← Category.assoc, hs, Category.id_comp]) trivial
  refine ⟨g, MorphismProperty.Over.Hom.ext ?_⟩
  apply pullback.hom_ext
  · change ((spacesEtalePullback f).map g).left ≫ qV = c.left ≫ qV
    simp only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left,
      qV, pullback.lift_fst]
    change qU ≫ (s ≫ j ≫ v) = c.left ≫ qV
    rw [← Category.assoc qU s, ← Category.assoc, hsj, hkv]
  · simpa only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left,
      pullback.lift_snd] using hc.symm

set_option backward.isDefEq.respectTransparency false in
/-- Descend a map after first constructing it on an étale scheme atlas.
Faithfulness gives compatibility on its represented kernel pair, and the
atlas coequalizer in fppf sheaves glues the local map (Stacks, Tag 05ZH). -/
theorem spacesEtalePullback_descends_image
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {U V : spacesEtaleSite Y}
    (c : (spacesEtalePullback f).obj U ⟶ (spacesEtalePullback f).obj V) :
    ∃ g : U ⟶ V, (spacesEtalePullback f).map g = c := by
  obtain ⟨T, p₀, he, hs⟩ := U.left.atlas
  let p : ofOver T ⟶ U.left := p₀
  letI : Etale p := (SmallEtale.etale_iff p).mpr he
  letI : Etale U.hom := U.prop
  let W : spacesEtaleSite Y := MorphismProperty.Over.mk ⊤ (p ≫ U.hom)
    (Etale.etale_comp p U.hom)
  let a : W ⟶ U := MorphismProperty.Over.homMk p rfl trivial
  obtain ⟨d, hd⟩ := EtalePullbackDescent.descends_open_graph f
    ((spacesEtalePullback f).map a ≫ c)
  let R := kernelPair p he.rep
  let zt : ofOver R.left ⟶ ofOver T := ofOverMap R.t
  let zs : ofOver R.left ⟶ ofOver T := ofOverMap R.s
  letI : AlgebraicGeometry.Etale R.t.left := instEtale_kernelPair_t p he
  letI : Etale zt := EtalePullbackDescent.etale_ofOverMap R.t
  letI : Etale W.hom := W.prop
  let RW : spacesEtaleSite Y := MorphismProperty.Over.mk ⊤ (zt ≫ W.hom)
    (Etale.etale_comp zt W.hom)
  have hpker : zt ≫ p = zs ≫ p := (isKernelPair p he.rep).w
  let rt : RW ⟶ W := MorphismProperty.Over.homMk zt rfl trivial
  let rs : RW ⟶ W := MorphismProperty.Over.homMk zs (by
    change zs ≫ (p ≫ U.hom) = zt ≫ (p ≫ U.hom)
    simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ U.hom) hpker.symm) trivial
  have ha : rt ≫ a = rs ≫ a := MorphismProperty.Over.Hom.ext hpker
  have hsite : rt ≫ d = rs ≫ d := by
    apply spacesEtalePullback_reflects_equalizer f
    calc
      (spacesEtalePullback f).map (rt ≫ d) =
          (spacesEtalePullback f).map (rt ≫ a) ≫ c := by
            rw [Functor.map_comp, hd, Functor.map_comp, Category.assoc]
      _ = (spacesEtalePullback f).map (rs ≫ a) ≫ c := by rw [ha]
      _ = (spacesEtalePullback f).map (rs ≫ d) := by
            symm
            rw [Functor.map_comp, hd, Functor.map_comp, Category.assoc]
  have hcompat : zt ≫ d.left = zs ≫ d.left :=
    congrArg (fun z ↦ z.left) hsite
  obtain ⟨g₀, hfac⟩ := EtalePullbackDescent.exists_desc_atlas p he hs d.left hcompat
  have hg₀ : g₀ ≫ V.hom = U.hom := by
    apply EtalePullbackDescent.atlas_hom_ext p he hs
    calc
      p ≫ g₀ ≫ V.hom = (p ≫ g₀) ≫ V.hom := (Category.assoc _ _ _).symm
      _ = d.left ≫ V.hom := by rw [hfac]
      _ = p ≫ U.hom := d.w
  let g : U ⟶ V := MorphismProperty.Over.homMk g₀ hg₀ trivial
  have hag : a ≫ g = d := MorphismProperty.Over.Hom.ext hfac
  have hmap : (spacesEtalePullback f).map a ≫ (spacesEtalePullback f).map g =
      (spacesEtalePullback f).map a ≫ c := by
    rw [← Functor.map_comp, hag, hd]
  letI : Surjective p := ⟨fun x ↦ by
    obtain ⟨t, ht⟩ := (Points.isOpenQuotientMap_mapOfOver p he hs).surjective x
    exact ⟨ofOver.pointsEquiv T t, ht⟩⟩
  letI : Surjective ((spacesEtalePullback f).map a).left :=
    Surjective.of_isPullback (EtalePullbackDescent.map_isPullback f a).flip
      (inferInstance : Surjective p)
  letI : Etale ((spacesEtalePullback f).obj V).hom :=
    ((spacesEtalePullback f).obj V).prop
  refine ⟨g, MorphismProperty.Over.Hom.ext ?_⟩
  apply EtalePullbackDescent.hom_ext_of_surjective
    ((spacesEtalePullback f).obj V).hom ((spacesEtalePullback f).map a).left
    ((spacesEtalePullback f).map g).left c.left
    (((spacesEtalePullback f).map g).w.trans c.w.symm)
  exact congrArg (fun z ↦ z.left) hmap

/-- Base change along an integral, universally injective, surjective morphism
is full on the spaces-étale site. -/
theorem spacesEtalePullback_full
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).Full where
  map_surjective := by
    intro U V c
    exact spacesEtalePullback_descends_image f c

namespace EtalePullbackDescent

/-- The universal topological condition used for scheme descent follows from
the three hypotheses of Tag 05ZH, after every base change. -/
theorem universalHomeomorphism_of_integral
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    UniversalHomeomorphism f := by
  constructor
  intro P Z i j q sq
  letI : IsIntegralHom q := isIntegralHom_of_isPullback sq.flip inferInstance
  letI : UniversallyInjective q := UniversallyInjective.of_isPullback sq.flip inferInstance
  letI : Surjective q := Surjective.of_isPullback sq.flip inferInstance
  exact ⟨Points.continuous_map q, isOpenMap_of_integral q,
    UniversallyInjective.map_injective, Surjective.spec q⟩

set_option backward.isDefEq.respectTransparency false in
/-- Choose the two scheme atlases in Tag 05ZH inside Prop. The second scheme
is the actual kernel pair of the covering map to `U`; both schemes are étale
over the represented pullback of the first atlas. -/
theorem exists_scheme_atlas_pair
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (U : spacesEtaleSite X) :
    ∃ (W XW T R : Over S) (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X)
      (g : XW ⟶ W) (p : ofOver T ⟶ U.left) (a : T ⟶ XW) (r₀ r₁ : R ⟶ T),
      Etale w ∧ Surjective w ∧ IsPullback x (ofOverMap g) f w ∧
      AlgebraicGeometry.UniversalHomeomorphism g.left ∧
      Etale p ∧ Surjective p ∧ AlgebraicGeometry.Etale a.left ∧
      ofOverMap a ≫ x = p ≫ U.hom ∧
      AlgebraicGeometry.Etale r₀.left ∧
      IsPullback (ofOverMap r₀) (ofOverMap r₁) p p := by
  obtain ⟨W, w₀, hw, hsw⟩ := Y.atlas
  let w : ofOver W ⟶ Y := w₀
  letI : Etale (X := ofOver W) (Y := Y) w := (SmallEtale.etale_iff w).mpr hw
  letI : Surjective (X := ofOver W) (Y := Y) w := ⟨fun y ↦ by
    obtain ⟨t, ht⟩ := (Points.isOpenQuotientMap_mapOfOver w hw hsw).surjective y
    exact ⟨ofOver.pointsEquiv W t, ht⟩⟩
  have hf := (IsIntegralHom.iff_presheaf f).mp (inferInstance : IsIntegralHom f)
  obtain ⟨XW, g, x₀, sq⟩ := hf.rep w
  let x : ofOver XW ⟶ X := x₀
  have sqSpace : IsPullback (C := AlgebraicSpace S) x (ofOverMap g) f w := nativeSquareOfPresheaf sq
  have hg : AlgebraicGeometry.UniversalHomeomorphism g.left :=
    (universalHomeomorphism_presheaf_of_universalHomeomorphism hf.rep
      (universalHomeomorphism_of_integral f)).property w x g sq
  letI : Etale (X := ofOver XW) (Y := X) x := Etale.of_isPullback sqSpace.flip inferInstance
  letI : Surjective (X := ofOver XW) (Y := X) x :=
    Surjective.of_isPullback sqSpace.flip inferInstance
  letI : Etale U.hom := U.prop
  let P := pullback U.hom x
  obtain ⟨T, q, hq, hsq⟩ := P.atlas
  let q' : ofOver T ⟶ P := q
  letI : Etale q' := (SmallEtale.etale_iff q').mpr hq
  letI : Surjective q' := ⟨fun y ↦ by
    obtain ⟨t, ht⟩ := (Points.isOpenQuotientMap_mapOfOver q' hq hsq).surjective y
    exact ⟨ofOver.pointsEquiv T t, ht⟩⟩
  let p : ofOver T ⟶ U.left := q' ≫ pullback.fst U.hom x
  let a : T ⟶ XW := yoneda.preimage (q' ≫ pullback.snd U.hom x)
  have ha : ofOverMap a = q' ≫ pullback.snd U.hom x := yoneda.map_preimage _
  letI : Surjective (pullback.fst U.hom x) := Surjective.of_isPullback
    (IsPullback.of_hasPullback U.hom x).flip inferInstance
  letI : Etale p := inferInstanceAs (Etale (q' ≫ pullback.fst U.hom x))
  letI : Surjective p := inferInstanceAs (Surjective (q' ≫ pullback.fst U.hom x))
  have hpa : ofOverMap a ≫ x = p ≫ U.hom := by
    rw [ha, Category.assoc, ← pullback.condition, ← Category.assoc]
  have hea : AlgebraicGeometry.Etale a.left := by
    have h : Etale (ofOverMap a) := by
      rw [ha]
      infer_instance
    exact MorphismProperty.of_relative_map
      (P := MorphismProperty.over (@AlgebraicGeometry.Etale)) (F := yoneda) (f := a)
      ((SmallEtale.etale_iff (ofOverMap a)).mp h)
  have hp := (SmallEtale.etale_iff p).mp (inferInstance : Etale p)
  obtain ⟨R, r₁, r, sr⟩ := hp.rep p
  let r₀ : R ⟶ T := yoneda.preimage r
  have hr : ofOverMap r₀ = r := yoneda.map_preimage _
  have sr' : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u)
      (ofOverMap r₀) (ofOverMap r₁) p p := hr.symm ▸ sr
  have her : AlgebraicGeometry.Etale r₀.left :=
    hp.property p (ofOverMap r₁) r₀ sr'.flip
  exact ⟨W, XW, T, R, w, x, g, p, a, r₀, r₁, inferInstance, inferInstance,
    sqSpace, hg, inferInstance, inferInstance, hea, hpa, her,
    nativeSquareOfPresheaf sr'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Choose the two scheme atlases in Tag 05ZH inside Prop. The second scheme
is the actual kernel pair of the covering map to `U`; both schemes are étale
over the represented pullback of the first atlas. -/
theorem exists_scheme_atlas_pair_of_isThickening
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f]
    [IsThickening f] (U : spacesEtaleSite X) :
    ∃ (W XW T R : Over S) (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X)
      (g : XW ⟶ W) (p : ofOver T ⟶ U.left) (a : T ⟶ XW) (r₀ r₁ : R ⟶ T),
      Etale w ∧ Surjective w ∧ IsPullback x (ofOverMap g) f w ∧
      AlgebraicGeometry.UniversalHomeomorphism g.left ∧
      AlgebraicGeometry.IsThickening g.left ∧
      Etale p ∧ Surjective p ∧ AlgebraicGeometry.Etale a.left ∧
      ofOverMap a ≫ x = p ≫ U.hom ∧
      AlgebraicGeometry.Etale r₀.left ∧
      IsPullback (ofOverMap r₀) (ofOverMap r₁) p p := by
  obtain ⟨W, w₀, hw, hsw⟩ := Y.atlas
  let w : ofOver W ⟶ Y := w₀
  letI : Etale (X := ofOver W) (Y := Y) w := (SmallEtale.etale_iff w).mpr hw
  letI : Surjective (X := ofOver W) (Y := Y) w := ⟨fun y ↦ by
    obtain ⟨t, ht⟩ := (Points.isOpenQuotientMap_mapOfOver w hw hsw).surjective y
    exact ⟨ofOver.pointsEquiv W t, ht⟩⟩
  have hf := (inferInstance : IsClosedImmersion f).presheaf
  obtain ⟨XW, g, x₀, sq⟩ := hf.rep w
  let x : ofOver XW ⟶ X := x₀
  have sqSpace : IsPullback (C := AlgebraicSpace S) x (ofOverMap g) f w := nativeSquareOfPresheaf sq
  have hg : AlgebraicGeometry.UniversalHomeomorphism g.left :=
    (universalHomeomorphism_presheaf_of_universalHomeomorphism hf.rep
      (universalHomeomorphism_of_integral f)).property w x g sq
  letI : AlgebraicGeometry.IsClosedImmersion g.left := hf.property w x₀ g sq
  letI : AlgebraicGeometry.UniversalHomeomorphism g.left := hg
  letI : AlgebraicGeometry.IsThickening g.left :=
    { toIsClosedImmersion := inferInstance,
      toSurjective := ⟨g.left.isHomeomorph.surjective⟩ }
  letI : Etale (X := ofOver XW) (Y := X) x := Etale.of_isPullback sqSpace.flip inferInstance
  letI : Surjective (X := ofOver XW) (Y := X) x :=
    Surjective.of_isPullback sqSpace.flip inferInstance
  letI : Etale U.hom := U.prop
  let P := pullback U.hom x
  obtain ⟨T, q, hq, hsq⟩ := P.atlas
  let q' : ofOver T ⟶ P := q
  letI : Etale q' := (SmallEtale.etale_iff q').mpr hq
  letI : Surjective q' := ⟨fun y ↦ by
    obtain ⟨t, ht⟩ := (Points.isOpenQuotientMap_mapOfOver q' hq hsq).surjective y
    exact ⟨ofOver.pointsEquiv T t, ht⟩⟩
  let p : ofOver T ⟶ U.left := q' ≫ pullback.fst U.hom x
  let a : T ⟶ XW := yoneda.preimage (q' ≫ pullback.snd U.hom x)
  have ha : ofOverMap a = q' ≫ pullback.snd U.hom x := yoneda.map_preimage _
  letI : Surjective (pullback.fst U.hom x) := Surjective.of_isPullback
    (IsPullback.of_hasPullback U.hom x).flip inferInstance
  letI : Etale p := inferInstanceAs (Etale (q' ≫ pullback.fst U.hom x))
  letI : Surjective p := inferInstanceAs (Surjective (q' ≫ pullback.fst U.hom x))
  have hpa : ofOverMap a ≫ x = p ≫ U.hom := by
    rw [ha, Category.assoc, ← pullback.condition, ← Category.assoc]
  have hea : AlgebraicGeometry.Etale a.left := by
    have h : Etale (ofOverMap a) := by
      rw [ha]
      infer_instance
    exact MorphismProperty.of_relative_map
      (P := MorphismProperty.over (@AlgebraicGeometry.Etale)) (F := yoneda) (f := a)
      ((SmallEtale.etale_iff (ofOverMap a)).mp h)
  have hp := (SmallEtale.etale_iff p).mp (inferInstance : Etale p)
  obtain ⟨R, r₁, r, sr⟩ := hp.rep p
  let r₀ : R ⟶ T := yoneda.preimage r
  have hr : ofOverMap r₀ = r := yoneda.map_preimage _
  have sr' : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u)
      (ofOverMap r₀) (ofOverMap r₁) p p := hr.symm ▸ sr
  have her : AlgebraicGeometry.Etale r₀.left :=
    hp.property p (ofOverMap r₁) r₀ sr'.flip
  exact ⟨W, XW, T, R, w, x, g, p, a, r₀, r₁, inferInstance, inferInstance,
    sqSpace, hg, inferInstance, inferInstance, inferInstance, hea, hpa, her,
    nativeSquareOfPresheaf sr'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Scheme topological invariance over a specified atlas square, with its
comparison to the actual spaces-étale pullback and both projections. -/
theorem exists_descended_chart
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {W XW T : Over S} (w : ofOver W ⟶ Y) [Etale w]
    (x : ofOver XW ⟶ X) (g : XW ⟶ W)
    [AlgebraicGeometry.UniversalHomeomorphism g.left]
    (sq : IsPullback x (ofOverMap g) f w)
    (a : T ⟶ XW) [AlgebraicGeometry.Etale a.left] :
    ∃ (V : smallEtaleSite Y) (v : V.left ⟶ W) (b : T ⟶ V.left),
      AlgebraicGeometry.Etale v.left ∧ ofOverMap v ≫ w = V.hom ∧
      ∃ e : ofOver T ≅ ((spacesEtalePullback f).obj
          ((smallEtaleToSpaces Y).obj V)).left,
        e.hom ≫ pullback.fst V.hom f = ofOverMap b ∧
        e.hom ≫ ((spacesEtalePullback f).obj
          ((smallEtaleToSpaces Y).obj V)).hom = ofOverMap a ≫ x := by
  let A : XW.left.Etale := MorphismProperty.Over.mk ⊤ a.left inferInstance
  obtain ⟨E, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (Scheme.smallEtalePullback g.left) A
  let eLeft : pullback E.hom g.left ≅ T.left :=
    { hom := e.hom.left
      inv := e.inv.left
      hom_inv_id := congrArg (fun z ↦ z.left) e.hom_inv_id
      inv_hom_id := congrArg (fun z ↦ z.left) e.inv_hom_id }
  let b₀ := e.inv.left ≫ pullback.fst E.hom g.left
  have hb : b₀ ≫ E.hom = a.left ≫ g.left := by
    dsimp only [b₀]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun z ↦ z ≫ g.left) e.inv.w
  let D : Over S := Over.mk (E.hom ≫ W.hom)
  let v : D ⟶ W := Over.homMk E.hom rfl
  let b : T ⟶ D := Over.homMk b₀ (by
    change b₀ ≫ (E.hom ≫ W.hom) = T.hom
    rw [← Category.assoc, hb, Category.assoc, g.w, a.w])
  have hs : IsPullback b₀ a.left E.hom g.left :=
    IsPullback.of_iso_pullback ⟨hb⟩ eLeft.symm rfl e.inv.w
  have hsOver : IsPullback b a v g := by
    apply IsPullback.of_map (Over.forget S) (f := b) (g := a) (h := v) (i := g)
      (by ext; exact hb)
    exact hs
  letI : AlgebraicGeometry.Etale v.left := E.prop
  letI : Etale (ofOverMap v) := etale_ofOverMap v
  let V : smallEtaleSite Y := smallEtaleSite.mk (ofOverMap v ≫ w)
    (Etale.etale_comp _ _)
  have totalSq : IsPullback (ofOverMap b) (ofOverMap a ≫ x) V.hom f :=
    (nativeSquareOfPresheaf (hsOver.map yoneda)).paste_vert sq.flip
  exact ⟨V, v, b, E.prop, rfl,
    totalSq.isoIsPullback _ _ (IsPullback.of_hasPullback V.hom f),
    totalSq.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback V.hom f),
    totalSq.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback V.hom f)⟩

/-- A chart over a specified square, including the two structural projections.
The comparison is part of the constructed output, not a choice of input iso. -/
structure DescendedChart {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {W XW T : Over S} (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X)
    (a : T ⟶ XW) where
  chart : smallEtaleSite Y
  toAtlas : chart.left ⟶ W
  fromReduction : T ⟶ chart.left
  etale_toAtlas : AlgebraicGeometry.Etale toAtlas.left
  toAtlas_fac : ofOverMap toAtlas ≫ w = chart.hom
  comparison : ofOver T ≅ ((spacesEtalePullback f).obj
    ((smallEtaleToSpaces Y).obj chart)).left
  comparison_fst : comparison.hom ≫ pullback.fst chart.hom f = ofOverMap fromReduction
  comparison_snd : comparison.hom ≫ ((spacesEtalePullback f).obj
    ((smallEtaleToSpaces Y).obj chart)).hom = ofOverMap a ≫ x

set_option backward.isDefEq.respectTransparency false in
/-- Thickening descent over a specified atlas square. The scheme object and
comparison come from the actual glued lift, not essential surjectivity of the
general topological-invariance functor. Both projection formulas are retained. -/
def thickeningDescendedChart
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {W XW T : Over S} (w : ofOver W ⟶ Y) [Etale w]
    (x : ofOver XW ⟶ X) (g : XW ⟶ W)
    [AlgebraicGeometry.IsThickening g.left]
    (sq : IsPullback x (ofOverMap g) f w)
    (a : T ⟶ XW) [AlgebraicGeometry.Etale a.left] :
    DescendedChart f w x a := by
  let A : XW.left.Etale := MorphismProperty.Over.mk ⊤ a.left inferInstance
  let E := (Scheme.etaleOverPullbackLift g.left).obj A
  let e := Scheme.etaleOverPullbackLift_objIso g.left A
  let eLeft : pullback E.hom g.left ≅ T.left :=
    { hom := e.hom.left
      inv := e.inv.left
      hom_inv_id := congrArg (fun z ↦ z.left) e.hom_inv_id
      inv_hom_id := congrArg (fun z ↦ z.left) e.inv_hom_id }
  let b₀ := e.inv.left ≫ pullback.fst E.hom g.left
  have hb : b₀ ≫ E.hom = a.left ≫ g.left := by
    dsimp only [b₀]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun z ↦ z ≫ g.left) e.inv.w
  let D : Over S := Over.mk (E.hom ≫ W.hom)
  let v : D ⟶ W := Over.homMk E.hom rfl
  let b : T ⟶ D := Over.homMk b₀ (by
    change b₀ ≫ (E.hom ≫ W.hom) = T.hom
    rw [← Category.assoc, hb, Category.assoc, g.w, a.w])
  have hs : IsPullback b₀ a.left E.hom g.left :=
    IsPullback.of_iso_pullback ⟨hb⟩ eLeft.symm rfl e.inv.w
  have hsOver : IsPullback b a v g := by
    apply IsPullback.of_map (Over.forget S) (f := b) (g := a) (h := v) (i := g)
      (by ext; exact hb)
    exact hs
  letI : AlgebraicGeometry.Etale v.left := E.prop
  letI : Etale (ofOverMap v) := etale_ofOverMap v
  let V : smallEtaleSite Y := smallEtaleSite.mk (ofOverMap v ≫ w)
    (Etale.etale_comp _ _)
  have totalSq : IsPullback (ofOverMap b) (ofOverMap a ≫ x) V.hom f :=
    (nativeSquareOfPresheaf (hsOver.map yoneda)).paste_vert sq.flip
  exact ⟨V, v, b, E.prop, rfl,
    totalSq.isoIsPullback _ _ (IsPullback.of_hasPullback V.hom f),
    totalSq.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback V.hom f),
    totalSq.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback V.hom f)⟩

/-- The descended chart uses the actual glued scheme object. -/
@[simp] theorem thickeningDescendedChart_left
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {W XW T : Over S} (w : ofOver W ⟶ Y) [Etale w]
    (x : ofOver XW ⟶ X) (g : XW ⟶ W)
    [AlgebraicGeometry.IsThickening g.left]
    (sq : IsPullback x (ofOverMap g) f w)
    (a : T ⟶ XW) [AlgebraicGeometry.Etale a.left] :
    (thickeningDescendedChart f w x g sq a).chart.left.left =
      ((Scheme.etaleOverPullbackLift g.left).obj
        (MorphismProperty.Over.mk ⊤ a.left inferInstance)).left := rfl

/-- The map from the reduced chart is the inverse reduction comparison followed
by the first projection of the prescribed scheme pullback. -/
@[simp] theorem thickeningDescendedChart_fromReduction_left
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {W XW T : Over S} (w : ofOver W ⟶ Y) [Etale w]
    (x : ofOver XW ⟶ X) (g : XW ⟶ W)
    [AlgebraicGeometry.IsThickening g.left]
    (sq : IsPullback x (ofOverMap g) f w)
    (a : T ⟶ XW) [AlgebraicGeometry.Etale a.left] :
    (thickeningDescendedChart f w x g sq a).fromReduction.left =
      (Scheme.etaleOverPullbackLift_objIso g.left
        (MorphismProperty.Over.mk ⊤ a.left inferInstance)).inv.left ≫
      pullback.fst
        ((Scheme.etaleOverPullbackLift g.left).obj
          (MorphismProperty.Over.mk ⊤ a.left inferInstance)).hom g.left := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Thickening descent over a specified atlas square. The scheme object and
comparison come from the actual glued lift, not essential surjectivity of the
general topological-invariance functor. Both projection formulas are retained. -/
theorem exists_descended_chart_of_isThickening
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {W XW T : Over S} (w : ofOver W ⟶ Y) [Etale w]
    (x : ofOver XW ⟶ X) (g : XW ⟶ W)
    [AlgebraicGeometry.IsThickening g.left]
    (sq : IsPullback x (ofOverMap g) f w)
    (a : T ⟶ XW) [AlgebraicGeometry.Etale a.left] :
    ∃ (V : smallEtaleSite Y) (v : V.left ⟶ W) (b : T ⟶ V.left),
      AlgebraicGeometry.Etale v.left ∧ ofOverMap v ≫ w = V.hom ∧
      ∃ e : ofOver T ≅ ((spacesEtalePullback f).obj
          ((smallEtaleToSpaces Y).obj V)).left,
        e.hom ≫ pullback.fst V.hom f = ofOverMap b ∧
        e.hom ≫ ((spacesEtalePullback f).obj
          ((smallEtaleToSpaces Y).obj V)).hom = ofOverMap a ≫ x := by
  let d := thickeningDescendedChart f w x g sq a
  exact ⟨d.chart, d.toAtlas, d.fromReduction, d.etale_toAtlas, d.toAtlas_fac,
    d.comparison, d.comparison_fst, d.comparison_snd⟩

set_option backward.isDefEq.respectTransparency false in
/-- The atlas and its twofold intersection in the last paragraph of Tag 05ZH.
All scheme-descent witnesses stay in Prop. The isomorphisms use the actual
`spacesEtalePullback`, commute with both structural projections, and identify
the pullbacks of the two descended arrows with the kernel-pair projections. -/
theorem exists_descended_atlas_pair
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (U : spacesEtaleSite X) :
    ∃ (W XW : Over S) (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X) (g : XW ⟶ W),
      Etale w ∧ Surjective w ∧ IsPullback x (ofOverMap g) f w ∧
      AlgebraicGeometry.UniversalHomeomorphism g.left ∧
      ∃ (T R : smallEtaleSite X)
        (p : (smallEtaleToSpaces X).obj T ⟶ U)
        (r₀ r₁ : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T),
        Etale p.left ∧ Surjective p.left ∧ IsPullback r₀.left r₁.left p.left p.left ∧
        ∃ (a : T.left ⟶ XW) (aR : R.left ⟶ XW),
          AlgebraicGeometry.Etale a.left ∧ AlgebraicGeometry.Etale aR.left ∧
          ofOverMap a ≫ x = T.hom ∧ ofOverMap aR ≫ x = R.hom ∧
          ∃ (V' V'' : smallEtaleSite Y) (v : V'.left ⟶ W) (vR : V''.left ⟶ W)
            (b : T.left ⟶ V'.left) (bR : R.left ⟶ V''.left),
            AlgebraicGeometry.Etale v.left ∧ AlgebraicGeometry.Etale vR.left ∧
            ofOverMap v ≫ w = V'.hom ∧ ofOverMap vR ≫ w = V''.hom ∧
            ∃ (eT : (smallEtaleToSpaces X).obj T ≅
                  (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V'))
              (eR : (smallEtaleToSpaces X).obj R ≅
                  (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V''))
              (d₀ d₁ : (smallEtaleToSpaces Y).obj V'' ⟶ (smallEtaleToSpaces Y).obj V'),
              eT.hom.left ≫ pullback.fst V'.hom f = ofOverMap b ∧
              eR.hom.left ≫ pullback.fst V''.hom f = ofOverMap bR ∧
              eT.hom.left ≫ pullback.snd V'.hom f = T.hom ∧
              eR.hom.left ≫ pullback.snd V''.hom f = R.hom ∧
              eR.hom ≫ (spacesEtalePullback f).map d₀ = r₀ ≫ eT.hom ∧
              eR.hom ≫ (spacesEtalePullback f).map d₁ = r₁ ≫ eT.hom := by
  obtain ⟨W, XW, T₀, R₀, w, x, g, p₀, a, r₀, r₁,
    hw, hsw, sq, hg, hp, hsp, ha, hpa, hr, sr⟩ := exists_scheme_atlas_pair f U
  letI := hw
  letI := hg
  letI := hp
  letI := ha
  letI := hr
  letI : Etale U.hom := U.prop
  let T : smallEtaleSite X := smallEtaleSite.mk (p₀ ≫ U.hom) (Etale.etale_comp _ _)
  let aR : R₀ ⟶ XW := r₀ ≫ a
  letI : AlgebraicGeometry.Etale aR.left :=
    inferInstanceAs (AlgebraicGeometry.Etale (r₀.left ≫ a.left))
  letI : Etale (ofOverMap r₀) := etale_ofOverMap r₀
  let R : smallEtaleSite X := smallEtaleSite.mk (ofOverMap r₀ ≫ T.hom)
    (Etale.etale_comp _ _)
  let p : (smallEtaleToSpaces X).obj T ⟶ U :=
    MorphismProperty.Over.homMk p₀ rfl trivial
  let rt : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T :=
    MorphismProperty.Over.homMk (ofOverMap r₀) rfl trivial
  let rs : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T :=
    MorphismProperty.Over.homMk (ofOverMap r₁) (by
      change ofOverMap r₁ ≫ (p₀ ≫ U.hom) = ofOverMap r₀ ≫ (p₀ ≫ U.hom)
      simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ U.hom) sr.w.symm) trivial
  have hRa : ofOverMap aR ≫ x = R.hom := by
    change ofOverMap (r₀ ≫ a) ≫ x = ofOverMap r₀ ≫ (p₀ ≫ U.hom)
    have hm : ofOverMap (r₀ ≫ a) = ofOverMap r₀ ≫ ofOverMap a := yoneda.map_comp _ _
    rw [hm, Category.assoc, hpa]
  obtain ⟨V', v, b, hv, hvw, cT, hcT₁, hcT₂⟩ := exists_descended_chart f w x g sq a
  obtain ⟨V'', vR, bR, hvR, hvRw, cR, hcR₁, hcR₂⟩ :=
    exists_descended_chart f w x g sq aR
  let eT : (smallEtaleToSpaces X).obj T ≅
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V') :=
    MorphismProperty.Over.isoMk cT (hcT₂.trans hpa)
  let eR : (smallEtaleToSpaces X).obj R ≅
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V'') :=
    MorphismProperty.Over.isoMk cR (hcR₂.trans hRa)
  obtain ⟨d₀, hd₀⟩ := spacesEtalePullback_descends_image f (eR.inv ≫ rt ≫ eT.hom)
  obtain ⟨d₁, hd₁⟩ := spacesEtalePullback_descends_image f (eR.inv ≫ rs ≫ eT.hom)
  refine ⟨W, XW, w, x, g, hw, hsw, sq, hg, T, R, p, rt, rs, hp, hsp, sr,
    a, aR, ha, inferInstance, hpa, hRa, V', V'', v, vR, b, bR, hv, hvR,
    hvw, hvRw, eT, eR, d₀, d₁, hcT₁, hcR₁, eT.hom.w, eR.hom.w, ?_, ?_⟩
  · rw [hd₀, Iso.hom_inv_id_assoc]
  · rw [hd₁, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Descend a specified scheme atlas and its kernel pair along a scheme
thickening over an atlas square. This version uses actual scheme étale lifts
for both charts. The pullbacks of the descended arrows are the specified
kernel-pair projections. No general scheme topological invariance is used. -/
theorem exists_descended_atlas_pair_of_isThickening
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (U : spacesEtaleSite X)
    (W XW T₀ R₀ : Over S) (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X)
    (g : XW ⟶ W) [AlgebraicGeometry.IsThickening g.left]
    (p₀ : ofOver T₀ ⟶ U.left) (a : T₀ ⟶ XW) (r₀ r₁ : R₀ ⟶ T₀)
    (hw : Etale w) (hsw : Surjective w)
    (sq : IsPullback x (ofOverMap g) f w)
    (hg : AlgebraicGeometry.UniversalHomeomorphism g.left)
    (hp : Etale p₀) (hsp : Surjective p₀)
    (ha : AlgebraicGeometry.Etale a.left)
    (hpa : ofOverMap a ≫ x = p₀ ≫ U.hom)
    (hr : AlgebraicGeometry.Etale r₀.left)
    (sr : IsPullback (ofOverMap r₀) (ofOverMap r₁) p₀ p₀) :
    ∃ (W XW : Over S) (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X) (g : XW ⟶ W),
      Etale w ∧ Surjective w ∧ IsPullback x (ofOverMap g) f w ∧
      AlgebraicGeometry.UniversalHomeomorphism g.left ∧
      ∃ (T R : smallEtaleSite X)
        (p : (smallEtaleToSpaces X).obj T ⟶ U)
        (r₀ r₁ : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T),
        Etale p.left ∧ Surjective p.left ∧ IsPullback r₀.left r₁.left p.left p.left ∧
        ∃ (a : T.left ⟶ XW) (aR : R.left ⟶ XW),
          AlgebraicGeometry.Etale a.left ∧ AlgebraicGeometry.Etale aR.left ∧
          ofOverMap a ≫ x = T.hom ∧ ofOverMap aR ≫ x = R.hom ∧
          ∃ (V' V'' : smallEtaleSite Y) (v : V'.left ⟶ W) (vR : V''.left ⟶ W)
            (b : T.left ⟶ V'.left) (bR : R.left ⟶ V''.left),
            AlgebraicGeometry.Etale v.left ∧ AlgebraicGeometry.Etale vR.left ∧
            ofOverMap v ≫ w = V'.hom ∧ ofOverMap vR ≫ w = V''.hom ∧
            ∃ (eT : (smallEtaleToSpaces X).obj T ≅
                  (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V'))
              (eR : (smallEtaleToSpaces X).obj R ≅
                  (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V''))
              (d₀ d₁ : (smallEtaleToSpaces Y).obj V'' ⟶ (smallEtaleToSpaces Y).obj V'),
              eT.hom.left ≫ pullback.fst V'.hom f = ofOverMap b ∧
              eR.hom.left ≫ pullback.fst V''.hom f = ofOverMap bR ∧
              eT.hom.left ≫ pullback.snd V'.hom f = T.hom ∧
              eR.hom.left ≫ pullback.snd V''.hom f = R.hom ∧
              eR.hom ≫ (spacesEtalePullback f).map d₀ = r₀ ≫ eT.hom ∧
              eR.hom ≫ (spacesEtalePullback f).map d₁ = r₁ ≫ eT.hom := by
  letI := hw
  letI := hg
  letI := hp
  letI := ha
  letI := hr
  letI : Etale U.hom := U.prop
  let T : smallEtaleSite X := smallEtaleSite.mk (p₀ ≫ U.hom) (Etale.etale_comp _ _)
  let aR : R₀ ⟶ XW := r₀ ≫ a
  letI : AlgebraicGeometry.Etale aR.left :=
    inferInstanceAs (AlgebraicGeometry.Etale (r₀.left ≫ a.left))
  letI : Etale (ofOverMap r₀) := etale_ofOverMap r₀
  let R : smallEtaleSite X := smallEtaleSite.mk (ofOverMap r₀ ≫ T.hom)
    (Etale.etale_comp _ _)
  let p : (smallEtaleToSpaces X).obj T ⟶ U :=
    MorphismProperty.Over.homMk p₀ rfl trivial
  let rt : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T :=
    MorphismProperty.Over.homMk (ofOverMap r₀) rfl trivial
  let rs : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T :=
    MorphismProperty.Over.homMk (ofOverMap r₁) (by
      change ofOverMap r₁ ≫ (p₀ ≫ U.hom) = ofOverMap r₀ ≫ (p₀ ≫ U.hom)
      simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ U.hom) sr.w.symm) trivial
  have hRa : ofOverMap aR ≫ x = R.hom := by
    change ofOverMap (r₀ ≫ a) ≫ x = ofOverMap r₀ ≫ (p₀ ≫ U.hom)
    have hm : ofOverMap (r₀ ≫ a) = ofOverMap r₀ ≫ ofOverMap a := yoneda.map_comp _ _
    rw [hm, Category.assoc, hpa]
  obtain ⟨V', v, b, hv, hvw, cT, hcT₁, hcT₂⟩ := exists_descended_chart_of_isThickening f w x g sq a
  obtain ⟨V'', vR, bR, hvR, hvRw, cR, hcR₁, hcR₂⟩ :=
    exists_descended_chart_of_isThickening f w x g sq aR
  let eT : (smallEtaleToSpaces X).obj T ≅
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V') :=
    MorphismProperty.Over.isoMk cT (hcT₂.trans hpa)
  let eR : (smallEtaleToSpaces X).obj R ≅
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V'') :=
    MorphismProperty.Over.isoMk cR (hcR₂.trans hRa)
  obtain ⟨d₀, hd₀⟩ := spacesEtalePullback_descends_image f (eR.inv ≫ rt ≫ eT.hom)
  obtain ⟨d₁, hd₁⟩ := spacesEtalePullback_descends_image f (eR.inv ≫ rs ≫ eT.hom)
  refine ⟨W, XW, w, x, g, hw, hsw, sq, hg, T, R, p, rt, rs, hp, hsp, sr,
    a, aR, ha, inferInstance, hpa, hRa, V', V'', v, vR, b, bR, hv, hvR,
    hvw, hvRw, eT, eR, d₀, d₁, hcT₁, hcR₁, eT.hom.w, eR.hom.w, ?_, ?_⟩
  · rw [hd₀, Iso.hom_inv_id_assoc]
  · rw [hd₁, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- For a thickening of spaces, obtain an atlas and its kernel pair using the
actual scheme-thickening lifts on the represented atlas square. -/
theorem exists_descended_atlas_pair_of_spaceThickening
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f]
    [IsThickening f] (U : spacesEtaleSite X) :
    ∃ (W XW : Over S) (w : ofOver W ⟶ Y) (x : ofOver XW ⟶ X) (g : XW ⟶ W),
      Etale w ∧ Surjective w ∧ IsPullback x (ofOverMap g) f w ∧
      AlgebraicGeometry.UniversalHomeomorphism g.left ∧
      ∃ (T R : smallEtaleSite X)
        (p : (smallEtaleToSpaces X).obj T ⟶ U)
        (r₀ r₁ : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T),
        Etale p.left ∧ Surjective p.left ∧ IsPullback r₀.left r₁.left p.left p.left ∧
        ∃ (a : T.left ⟶ XW) (aR : R.left ⟶ XW),
          AlgebraicGeometry.Etale a.left ∧ AlgebraicGeometry.Etale aR.left ∧
          ofOverMap a ≫ x = T.hom ∧ ofOverMap aR ≫ x = R.hom ∧
          ∃ (V' V'' : smallEtaleSite Y) (v : V'.left ⟶ W) (vR : V''.left ⟶ W)
            (b : T.left ⟶ V'.left) (bR : R.left ⟶ V''.left),
            AlgebraicGeometry.Etale v.left ∧ AlgebraicGeometry.Etale vR.left ∧
            ofOverMap v ≫ w = V'.hom ∧ ofOverMap vR ≫ w = V''.hom ∧
            ∃ (eT : (smallEtaleToSpaces X).obj T ≅
                  (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V'))
              (eR : (smallEtaleToSpaces X).obj R ≅
                  (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V''))
              (d₀ d₁ : (smallEtaleToSpaces Y).obj V'' ⟶ (smallEtaleToSpaces Y).obj V'),
              eT.hom.left ≫ pullback.fst V'.hom f = ofOverMap b ∧
              eR.hom.left ≫ pullback.fst V''.hom f = ofOverMap bR ∧
              eT.hom.left ≫ pullback.snd V'.hom f = T.hom ∧
              eR.hom.left ≫ pullback.snd V''.hom f = R.hom ∧
              eR.hom ≫ (spacesEtalePullback f).map d₀ = r₀ ≫ eT.hom ∧
              eR.hom ≫ (spacesEtalePullback f).map d₁ = r₁ ≫ eT.hom := by
  obtain ⟨W, XW, T₀, R₀, w, x, g, p₀, a, r₀, r₁,
    hw, hsw, sq, hg, hthick, hp, hsp, ha, hpa, hr, sr⟩ :=
      exists_scheme_atlas_pair_of_isThickening f U
  letI := hthick
  exact exists_descended_atlas_pair_of_isThickening f U W XW T₀ R₀ w x g
    p₀ a r₀ r₁ hw hsw sq hg hp hsp ha hpa hr sr


end EtalePullbackDescent

set_option backward.isDefEq.respectTransparency false in
/-- Joint monicity of a pair of arrows between étale objects is reflected by
a surjective base change. This tests against arbitrary algebraic spaces, not
only against objects of the étale site. -/
theorem spacesEtalePullback_reflects_jointlyMono
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Surjective f] {R V : spacesEtaleSite Y} (t s : R ⟶ V)
    (h : JointlyMono₂ ((spacesEtalePullback f).map t).left
      ((spacesEtalePullback f).map s).left) : JointlyMono₂ t.left s.left := by
  let F := spacesEtalePullback f
  letI : Etale R.hom := R.prop
  constructor
  intro Z g k ht hs
  have wt : t.left ≫ V.hom = R.hom := t.w
  have hw : g ≫ R.hom = k ≫ R.hom := by
    calc
      g ≫ R.hom = (g ≫ t.left) ≫ V.hom := by rw [Category.assoc, wt]
      _ = (k ≫ t.left) ≫ V.hom := congrArg (fun z ↦ z ≫ V.hom) ht
      _ = k ≫ R.hom := by rw [Category.assoc, wt]
  let q := pullback.fst (g ≫ R.hom) f
  let x := pullback.snd (g ≫ R.hom) f
  letI : Surjective q := Surjective.of_isPullback
    (IsPullback.of_hasPullback (g ≫ R.hom) f).flip (inferInstance : Surjective f)
  have wx : q ≫ (g ≫ R.hom) = x ≫ f := pullback.condition
  let a : pullback (g ≫ R.hom) f ⟶ (F.obj R).left :=
    pullback.lift (q ≫ g) x (by
      exact (Category.assoc _ _ _).trans wx)
  let b : pullback (g ≫ R.hom) f ⟶ (F.obj R).left :=
    pullback.lift (q ≫ k) x (by
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun z ↦ q ≫ z) hw.symm).trans wx))
  have hc (l : R ⟶ V) (hl : g ≫ l.left = k ≫ l.left) :
      a ≫ (F.map l).left = b ≫ (F.map l).left := by
    apply pullback.hom_ext
    · simpa only [F, a, b, spacesEtalePullback,
        MorphismProperty.Over.pullback_map_left, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc] using congrArg (fun z ↦ q ≫ z) hl
    · have wl : (F.map l).left ≫ pullback.snd V.hom f =
          pullback.snd R.hom f := (F.map l).w
      rw [Category.assoc, wl, Category.assoc, wl]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have hab : a = b := h.right_cancellation a b (hc t ht) (hc s hs)
  apply EtalePullbackDescent.hom_ext_of_surjective R.hom q g k hw
  simpa only [a, b, pullback.lift_fst] using
    congrArg (fun z ↦ z ≫ pullback.fst R.hom f) hab

set_option backward.isDefEq.respectTransparency false in
/-- Once the two projections of a relation have descended, its reflexivity,
symmetry and transitivity descend by full faithfulness. The transitivity map
uses the actual pullback of the descended projections. Together with joint
monicity on arbitrary test spaces this descends the internal equivalence
relation needed in the essential-surjectivity argument of Stacks, Tag 05ZH. -/
theorem spacesEtalePullback_reflects_equivalenceRelation
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {R V : spacesEtaleSite Y} (t s : R ⟶ V)
    (h : IsEquivalenceRelation ((spacesEtalePullback f).map t).left
      ((spacesEtalePullback f).map s).left) : IsEquivalenceRelation t.left s.left := by
  obtain ⟨e⟩ := h.nonempty_equivalenceRelation
  let F := spacesEtalePullback f
  letI : Etale R.hom := R.prop
  letI : Etale V.hom := V.prop
  have wt : t.left ≫ V.hom = R.hom := t.w
  have ws : s.left ≫ V.hom = R.hom := s.w
  have wFt : (F.map t).left ≫ (F.obj V).hom = (F.obj R).hom := (F.map t).w
  have wFs : (F.map s).left ≫ (F.obj V).hom = (F.obj R).hom := (F.map s).w
  let rX : F.obj V ⟶ F.obj R := MorphismProperty.Over.homMk e.r (by
    rw [← wFt, ← Category.assoc, e.reflexivity₁, Category.id_comp])
  obtain ⟨r, hr⟩ := spacesEtalePullback_descends_image f rX
  have hr₁ : r ≫ t = 𝟙 V := by
    apply spacesEtalePullback_reflects_equalizer f
    rw [(spacesEtalePullback f).map_comp, hr, (spacesEtalePullback f).map_id]
    exact MorphismProperty.Over.Hom.ext e.reflexivity₁
  have hr₂ : r ≫ s = 𝟙 V := by
    apply spacesEtalePullback_reflects_equalizer f
    rw [(spacesEtalePullback f).map_comp, hr, (spacesEtalePullback f).map_id]
    exact MorphismProperty.Over.Hom.ext e.reflexivity₂
  let sX : F.obj R ⟶ F.obj R := MorphismProperty.Over.homMk e.s (by
    rw [← wFt, ← Category.assoc, e.symmetry₁, wFs, wFt])
  obtain ⟨σ, hσ⟩ := spacesEtalePullback_descends_image f sX
  have hσ₁ : σ ≫ t = s := by
    apply spacesEtalePullback_reflects_equalizer f
    rw [Functor.map_comp, hσ]
    exact MorphismProperty.Over.Hom.ext e.symmetry₁
  have hσ₂ : σ ≫ s = t := by
    apply spacesEtalePullback_reflects_equalizer f
    rw [Functor.map_comp, hσ]
    exact MorphismProperty.Over.Hom.ext e.symmetry₂
  letI : Etale t.left := Etale.of_comp_eq R.hom V.hom t.left t.w
  let a := pullback.fst s.left t.left
  let b := pullback.snd s.left t.left
  letI : Etale a := Etale.pullback_fst s.left (inferInstance : Etale t.left)
  let Q : spacesEtaleSite Y := MorphismProperty.Over.mk ⊤ (a ≫ R.hom)
    (Etale.etale_comp a R.hom)
  let α : Q ⟶ R := MorphismProperty.Over.homMk a rfl
  let β : Q ⟶ R := MorphismProperty.Over.homMk b (by
    change b ≫ R.hom = a ≫ R.hom
    calc
      b ≫ R.hom = (b ≫ t.left) ≫ V.hom := by rw [Category.assoc, wt]
      _ = (a ≫ s.left) ≫ V.hom := congrArg (fun z ↦ z ≫ V.hom)
        (pullback.condition (f := s.left) (g := t.left)).symm
      _ = a ≫ R.hom := by rw [Category.assoc, ws])
  have hαβ : α ≫ s = β ≫ t := MorphismProperty.Over.Hom.ext
    (pullback.condition (f := s.left) (g := t.left))
  have hw : (F.map α).left ≫ (F.map s).left =
      (F.map β).left ≫ (F.map t).left := by
    exact congrArg (fun z : F.obj Q ⟶ F.obj V ↦ z.left) (by
      simpa only [Functor.map_comp] using congrArg F.map hαβ)
  let eqSquare := IsPullback.of_isLimit e.isLimit
  let l := eqSquare.lift (F.map α).left (F.map β).left hw
  have hl₁ : (l ≫ e.t) ≫ (F.map t).left =
      (F.map α).left ≫ (F.map t).left := by
    rw [Category.assoc, e.transitivity₁, ← Category.assoc, eqSquare.lift_fst]
  have hl₂ : (l ≫ e.t) ≫ (F.map s).left =
      (F.map β).left ≫ (F.map s).left := by
    rw [Category.assoc, e.transitivity₂, ← Category.assoc, eqSquare.lift_snd]
  let τX : F.obj Q ⟶ F.obj R := MorphismProperty.Over.homMk (l ≫ e.t) (by
    have wFα : (F.map α).left ≫ (F.obj R).hom = (F.obj Q).hom := (F.map α).w
    rw [← wFt, ← Category.assoc, hl₁, Category.assoc, wFt, wFα])
  obtain ⟨τ, hτ⟩ := spacesEtalePullback_descends_image f τX
  have hτ₁ : τ ≫ t = α ≫ t := by
    apply spacesEtalePullback_reflects_equalizer f
    rw [Functor.map_comp, Functor.map_comp, hτ]
    exact MorphismProperty.Over.Hom.ext hl₁
  have hτ₂ : τ ≫ s = β ≫ s := by
    apply spacesEtalePullback_reflects_equalizer f
    rw [Functor.map_comp, Functor.map_comp, hτ]
    exact MorphismProperty.Over.Hom.ext hl₂
  exact ⟨⟨{
    toJointlyMono₂ := spacesEtalePullback_reflects_jointlyMono f t s e.toJointlyMono₂
    r := r.left
    reflexivity₁ := congrArg (fun z ↦ z.left) hr₁
    reflexivity₂ := congrArg (fun z ↦ z.left) hr₂
    s := σ.left
    symmetry₁ := congrArg (fun z ↦ z.left) hσ₁
    symmetry₂ := congrArg (fun z ↦ z.left) hσ₂
    c := pullback.cone s.left t.left
    isLimit := pullback.isLimit s.left t.left
    t := τ.left
    transitivity₁ := congrArg (fun z ↦ z.left) hτ₁
    transitivity₂ := congrArg (fun z ↦ z.left) hτ₂
  }⟩⟩

/-- The two arrows and the internal equivalence relation of a descended
atlas kernel pair descend together. All witnesses remain in this proposition. -/
theorem spacesEtalePullback_descends_equivalenceRelation
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {R V : spacesEtaleSite Y}
    (t s : (spacesEtalePullback f).obj R ⟶ (spacesEtalePullback f).obj V)
    (h : IsEquivalenceRelation t.left s.left) :
    ∃ t' s' : R ⟶ V, (spacesEtalePullback f).map t' = t ∧
      (spacesEtalePullback f).map s' = s ∧ IsEquivalenceRelation t'.left s'.left := by
  obtain ⟨t', ht⟩ := spacesEtalePullback_descends_image f t
  obtain ⟨s', hs⟩ := spacesEtalePullback_descends_image f s
  refine ⟨t', s', ht, hs, spacesEtalePullback_reflects_equivalenceRelation f t' s' ?_⟩
  simpa only [ht, hs] using h

set_option backward.isDefEq.respectTransparency false in
open AlgebraicGeometry.Scheme.PreRelation in
/-- An equalizing map out of a scheme descends uniquely to its actual étale
quotient algebraic space. The map is quotient elimination followed by the
explicit small-site sheafification lift; no quotient object is selected from
an existence theorem. -/
theorem EtalePullbackDescent.exists_desc_etaleQuotient
    {S : Scheme.{u}} {U : Over S} (P : Scheme.PreRelation U)
    [P.IsEtaleEquivalenceRelation] {Y : AlgebraicSpace S} (p : ofOver U ⟶ Y)
    (w : ofOverMap P.t ≫ p = ofOverMap P.s ≫ p) :
    ∃! q : P.etaleQuotientSpace ⟶ Y, P.etaleQuotientMap ≫ q = p := by
  have hle : Scheme.etaleTopology ≤ Scheme.fppfTopology :=
    Precoverage.toGrothendieck_mono
      (Scheme.precoverage_mono fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩)
  have hleOver : Scheme.etaleTopology.over S ≤ Scheme.fppfTopology.over S := by
    intro T R hR
    rw [GrothendieckTopology.mem_over_iff] at hR ⊢
    exact hle _ hR
  let G : Sheaf (Scheme.etaleTopology.over S) (Type u) :=
    ⟨Y.functorOfPoints, Presheaf.IsSheaf.of_le hleOver Y.isSheaf⟩
  let η : P.quotientPresheaf ⟶ G.obj := P.quotientPresheafDescTo p w
  let q : P.etaleQuotientSpace ⟶ Y := P.etaleQuotientDesc p w
  have hq : P.etaleQuotientMap ≫ q = p := P.etaleQuotientMap_desc p w
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  apply Scheme.EtaleSheafification.lift_unique G η q'
  ext T x
  refine Quot.inductionOn x ?_
  intro a
  exact congrArg (fun z : ofOver U ⟶ Y ↦ z.app T a) hq'

namespace EtalePullbackDescent

set_option backward.isDefEq.respectTransparency false

/-- The actual presheaf image of an atlas has its represented kernel pair. -/
theorem atlasRange_isKernelPair {S : Scheme.{u}} {Z : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p) :
    IsKernelPair (Subfunctor.toRange p) (yoneda.map (kernelPair p he.rep).t)
      (yoneda.map (kernelPair p he.rep).s) := by
  apply IsKernelPair.cancel_right_of_mono (f₂ := (Subfunctor.range p).ι)
  simpa only [Subfunctor.toRange_ι] using isKernelPair p he.rep

/-- The image inclusion of a covering atlas is an isomorphism of small sheaves.
This proved certificate is used only to invert this specified inclusion. -/
theorem atlasImage_isIso {S : Scheme.{u}} {Z : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (hs : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p) :
    IsIso (Sheaf.imageι (sheafHom p)) := by
  letI := hs
  exact (Sheaf.isLocallySurjective_iff_isIso (sheafHom p)).mp inferInstance

/-- Equalizing the represented relation implies equalizing the genuine
presheaf fibre relation of `toRange`. Scheme kernel-pair lifts occur only in
this Prop proof, never in the data of the descended map. -/
theorem atlasRange_equalizes {S : Scheme.{u}} {Z H : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (d : ofOver T ⟶ H)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) :
    pullback.fst (Subfunctor.toRange p) (Subfunctor.toRange p) ≫ d =
      pullback.snd (Subfunctor.toRange p) (Subfunctor.toRange p) ≫ d := by
  change yoneda.map (kernelPair p he.rep).t ≫ (d : yoneda.obj T ⟶ H.functorOfPoints) =
    yoneda.map (kernelPair p he.rep).s ≫ (d : yoneda.obj T ⟶ H.functorOfPoints) at w
  let r := Subfunctor.toRange p
  have wp : pullback.fst r r ≫ p = pullback.snd r r ≫ p := by
    simpa only [r, Category.assoc, Subfunctor.toRange_ι] using
      congrArg (fun z ↦ z ≫ (Subfunctor.range p).ι) (pullback.condition (f := r) (g := r))
  let k := isKernelPair p he.rep
  let l := k.lift (pullback.fst r r) (pullback.snd r r) wp
  calc
    pullback.fst r r ≫ d = (l ≫ yoneda.map (kernelPair p he.rep).t) ≫ d := by
      rw [k.lift_fst]
    _ = (l ≫ yoneda.map (kernelPair p he.rep).s) ≫ d := by
      rw [Category.assoc, w, ← Category.assoc]
    _ = pullback.snd r r ≫ d := by rw [k.lift_snd]

/-- First descend to the actual presheaf image. The coequalizer is formed
from mathlib's explicit presheaf pullback of `toRange` and its proved regular
epimorphism, so no limit data is extracted from a scheme effectivity claim. -/
def atlasRangeDesc {S : Scheme.{u}} {Z H : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (d : ofOver T ⟶ H)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) :
    (Subfunctor.range p).toFunctor ⟶ H.functorOfPoints :=
  Cofork.IsColimit.desc
    (IsKernelPair.toCoequalizer
      (IsPullback.of_hasPullback (Subfunctor.toRange p) (Subfunctor.toRange p))
      (regularEpiOfEpi (Subfunctor.toRange p)))
    d (atlasRange_equalizes p he d w)

theorem toRange_atlasRangeDesc {S : Scheme.{u}} {Z H : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (d : ofOver T ⟶ H)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) :
    Subfunctor.toRange p ≫ atlasRangeDesc p he d w = d :=
  Cofork.IsColimit.π_desc'
    (IsKernelPair.toCoequalizer
      (IsPullback.of_hasPullback (Subfunctor.toRange p) (Subfunctor.toRange p))
      (regularEpiOfEpi (Subfunctor.toRange p))) d (atlasRange_equalizes p he d w)

/-- Canonical descent along a specified scheme atlas. The map is the extension
from its actual presheaf image, transported along the proved image inclusion;
it is not selected from `exists_desc_atlas`. -/
def atlasDesc {S : Scheme.{u}} {Z H : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (hs : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (d : ofOver T ⟶ H)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) : Z ⟶ H := by
  letI := atlasImage_isIso p hs
  let e : Sheaf.image (sheafHom p) ⟶ toSmallSheaf H := Sheaf.homEquiv.symm
    ((Subfunctor.range p).sheafifyLift (atlasRangeDesc p he d w)
      ((isSheaf_iff_isSheaf_of_type _ _).mp H.isSheaf))
  exact (inv (Sheaf.imageι (sheafHom p)) ≫ e).hom

/-- The explicit atlas descent recovers the specified local map. -/
@[reassoc]
theorem atlasDesc_fac {S : Scheme.{u}} {Z H : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (hs : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (d : ofOver T ⟶ H)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) : p ≫ atlasDesc p he hs d w = d := by
  letI := atlasImage_isIso p hs
  let e : Sheaf.image (sheafHom p) ⟶ toSmallSheaf H := Sheaf.homEquiv.symm
    ((Subfunctor.range p).sheafifyLift (atlasRangeDesc p he d w)
      ((isSheaf_iff_isSheaf_of_type _ _).mp H.isSheaf))
  have he' : Sheaf.toImage (sheafHom p) ≫ e = sheafHom d := by
    apply Sheaf.hom_ext
    change (Subfunctor.toRange p ≫ Subfunctor.homOfLe _) ≫
      (Subfunctor.range p).sheafifyLift (atlasRangeDesc p he d w)
        ((isSheaf_iff_isSheaf_of_type _ _).mp H.isSheaf) = d
    rw [Category.assoc, Subfunctor.to_sheafifyLift]
    exact toRange_atlasRangeDesc p he d w
  have h : sheafHom p ≫ inv (Sheaf.imageι (sheafHom p)) ≫ e = sheafHom d := by
    calc
      sheafHom p ≫ inv (Sheaf.imageι (sheafHom p)) ≫ e =
          (Sheaf.toImage (sheafHom p) ≫ Sheaf.imageι (sheafHom p)) ≫
            inv (Sheaf.imageι (sheafHom p)) ≫ e :=
        congrArg (fun k ↦ k ≫ inv (Sheaf.imageι (sheafHom p)) ≫ e)
          (Sheaf.toImage_ι (sheafHom p)).symm
      _ = Sheaf.toImage (sheafHom p) ≫ e := by
        simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = sheafHom d := he'
  exact congrArg (fun z ↦ z.hom) h

/-- The actual quotient atlas is étale as a map of algebraic spaces. -/
theorem etaleQuotientMap_etale {S : Scheme.{u}} {V : Over S}
    (P : Scheme.PreRelation V) [P.IsEtaleEquivalenceRelation] :
    Etale P.etaleQuotientMap :=
  (SmallEtale.etale_iff P.etaleQuotientMap).mpr P.smallEtaleQuotientSheafMk_etale

/-- Its local surjectivity gives surjectivity on the associated point spaces. -/
theorem etaleQuotientMap_surjective {S : Scheme.{u}} {V : Over S}
    (P : Scheme.PreRelation V) [P.IsEtaleEquivalenceRelation] :
    Surjective P.etaleQuotientMap := by
  constructor
  intro y
  obtain ⟨t, ht⟩ := (Points.isOpenQuotientMap_mapOfOver P.etaleQuotientMap
    P.smallEtaleQuotientSheafMk_etale P.smallEtaleQuotientSheafMk_locallySurjective).surjective y
  exact ⟨ofOver.pointsEquiv V t, ht⟩

/-- The descended structural map is étale, by descent along the actual
surjective étale quotient atlas. No topological-invariance equivalence is used. -/
theorem etaleQuotientDesc_etale {S : Scheme.{u}} {V : Over S}
    (P : Scheme.PreRelation V) [P.IsEtaleEquivalenceRelation]
    {Y : AlgebraicSpace S} (v : ofOver V ⟶ Y) [Etale v]
    (w : ofOverMap P.t ≫ v = ofOverMap P.s ≫ v) :
    Etale (P.etaleQuotientDesc v w) := by
  letI := etaleQuotientMap_etale P
  letI := etaleQuotientMap_surjective P
  exact Etale.of_comp_eq_of_surjective P.etaleQuotientMap v
    (P.etaleQuotientDesc v w) (P.etaleQuotientMap_desc v w)

/-- A surjective étale scheme chart is a covering atlas for the small étale
topology. This connects the pointwise covering witness in atlas descent to
the local-surjectivity input of `atlasDesc`. -/
theorem atlas_locallySurjective_of_etale_surjective
    {S : Scheme.{u}} {Z : AlgebraicSpace S} {T : Over S}
    (p : ofOver T ⟶ Z) [Etale p] [Surjective p] :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p := by
  have he := (SmallEtale.etale_iff p).mp (inferInstance : Etale p)
  have hs := ofOver_presheaf_surjective_of_map (inferInstance : Surjective p).map_surjective
  apply (ofEtaleSurjective_isAtlas Z.isSheaf p _).2
  refine ⟨he.rep, ?_⟩
  intro A B g a b sq
  exact ⟨he.property g a b sq, hs.property g a b sq⟩

section QuotientComparison

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {V T : Over S}
variable (P : Scheme.PreRelation V) [P.IsEtaleEquivalenceRelation]
variable (v : ofOver V ⟶ Y)
variable (w : ofOverMap P.t ≫ v = ofOverMap P.s ≫ v)
variable (f : X ⟶ Y) (U : spacesEtaleSite X) (p : ofOver T ⟶ U.left)
variable (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
variable (hs : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
variable (a : ofOver T ⟶ ofOver V)
variable (ha : a ≫ v = (p ≫ U.hom) ≫ f)
variable (b : ofOver (kernelPair p he.rep).left ⟶ ofOver P.left)
variable (hb₀ : ofOverMap (kernelPair p he.rep).t ≫ a = b ≫ ofOverMap P.t)
variable (hb₁ : ofOverMap (kernelPair p he.rep).s ≫ a = b ≫ ofOverMap P.s)

include b hb₀ hb₁ in
/-- Compatibility of the atlas map with the actual quotient kernel pair. -/
theorem quotientAtlas_equalizes :
    ofOverMap (kernelPair p he.rep).t ≫ (a ≫ P.etaleQuotientMap) =
      ofOverMap (kernelPair p he.rep).s ≫ (a ≫ P.etaleQuotientMap) := by
  rw [← Category.assoc, hb₀, Category.assoc,
    P.isKernelPair_etaleQuotientMap.w, ← Category.assoc, ← hb₁, Category.assoc]

/-- The map to the specified quotient descended from the specified atlas. -/
def quotientComparisonToQuotient : U.left ⟶ P.etaleQuotientSpace :=
  atlasDesc p he hs (a ≫ P.etaleQuotientMap)
    (quotientAtlas_equalizes P U p he a b hb₀ hb₁)

@[reassoc]
theorem quotientComparisonToQuotient_atlas :
    p ≫ quotientComparisonToQuotient P U p he hs a b hb₀ hb₁ = a ≫ P.etaleQuotientMap :=
  atlasDesc_fac _ _ _ _ _

include ha in
/-- The quotient comparison lies over the specified structural map. -/
theorem quotientComparisonToQuotient_over :
    quotientComparisonToQuotient P U p he hs a b hb₀ hb₁ ≫ P.etaleQuotientDesc v w =
      U.hom ≫ f := by
  apply atlas_hom_ext p he hs
  rw [← Category.assoc, quotientComparisonToQuotient_atlas, Category.assoc,
    P.etaleQuotientMap_desc]
  exact ha

/-- The canonical comparison from `U` to the base change of the actual quotient.
Both components are fixed: the descended atlas map and `U.hom`. -/
def etaleQuotientComparison : U.left ⟶ pullback (P.etaleQuotientDesc v w) f :=
  pullback.lift (quotientComparisonToQuotient P U p he hs a b hb₀ hb₁) U.hom
    (quotientComparisonToQuotient_over P v w f U p he hs a ha b hb₀ hb₁)

@[reassoc]
theorem etaleQuotientComparison_snd :
    etaleQuotientComparison P v w f U p he hs a ha b hb₀ hb₁ ≫
      pullback.snd (P.etaleQuotientDesc v w) f = U.hom :=
  pullback.lift_snd _ _ _

/-- The comparison agrees with the given chart projection, on the actual atlas. -/
@[reassoc]
theorem etaleQuotientComparison_atlas_fst :
    p ≫ etaleQuotientComparison P v w f U p he hs a ha b hb₀ hb₁ ≫
      pullback.fst (P.etaleQuotientDesc v w) f = a ≫ P.etaleQuotientMap := by
  rw [etaleQuotientComparison, pullback.lift_fst]
  exact quotientComparisonToQuotient_atlas P U p he hs a b hb₀ hb₁

/-- Effectivity of the specified quotient comparison. The two Cartesian
hypotheses identify the atlas and its represented twofold intersection after
base change. This is a certificate for the already constructed morphism. -/
theorem etaleQuotientComparison_isIso
    (sqA : IsPullback a (p ≫ U.hom) v f)
    (sqB : IsPullback b (ofOverMap (kernelPair p he.rep).t ≫ p ≫ U.hom)
      (ofOverMap P.t ≫ v) f) :
    IsIso (etaleQuotientComparison P v w f U p he hs a ha b hb₀ hb₁) := by
  let c := etaleQuotientComparison P v w f U p he hs a ha b hb₀ hb₁
  let h := p ≫ c
  have hf : h ≫ pullback.fst (P.etaleQuotientDesc v w) f = a ≫ P.etaleQuotientMap :=
    etaleQuotientComparison_atlas_fst P v w f U p he hs a ha b hb₀ hb₁
  have hx : h ≫ pullback.snd (P.etaleQuotientDesc v w) f = p ≫ U.hom := by
    simpa only [h, c, Category.assoc] using congrArg (fun k ↦ p ≫ k)
      (etaleQuotientComparison_snd P v w f U p he hs a ha b hb₀ hb₁)
  have sqH : IsPullback h a (pullback.fst (P.etaleQuotientDesc v w) f)
      P.etaleQuotientMap := by
    apply IsPullback.of_right (h₁₂ := pullback.snd (P.etaleQuotientDesc v w) f)
      (h₂₂ := P.etaleQuotientDesc v w) ?_ hf
      (IsPullback.of_hasPullback (P.etaleQuotientDesc v w) f).flip
    simpa only [hx, P.etaleQuotientMap_desc] using sqA.flip
  letI : Etale h := Etale.of_isPullback sqH.flip (etaleQuotientMap_etale P)
  letI : Surjective h := Surjective.of_isPullback sqH.flip (etaleQuotientMap_surjective P)
  have heH := (SmallEtale.etale_iff h).mp (inferInstance : Etale h)
  have hsH := atlas_locallySurjective_of_etale_surjective h
  have sk : IsKernelPair p (ofOverMap (kernelPair p he.rep).t)
      (ofOverMap (kernelPair p he.rep).s) :=
    nativeSquareOfPresheaf (isKernelPair p he.rep)
  have skH : IsKernelPair h (ofOverMap (kernelPair h heH.rep).t)
      (ofOverMap (kernelPair h heH.rep).s) :=
    nativeSquareOfPresheaf (isKernelPair h heH.rep)
  let α := ofOverMap (kernelPair h heH.rep).t
  let β := ofOverMap (kernelPair h heH.rep).s
  have hq : (α ≫ a) ≫ P.etaleQuotientMap = (β ≫ a) ≫ P.etaleQuotientMap := by
    rw [Category.assoc, ← hf, ← Category.assoc, skH.w, Category.assoc, hf, ← Category.assoc]
  let r := P.isKernelPair_etaleQuotientMap.lift (α ≫ a) (β ≫ a) hq
  have hr : r ≫ (ofOverMap P.t ≫ v) = (α ≫ p ≫ U.hom) ≫ f := by
    rw [← Category.assoc, P.isKernelPair_etaleQuotientMap.lift_fst,
      Category.assoc, sqA.w]
    simp only [Category.assoc]
  let l := sqB.lift r (α ≫ p ≫ U.hom) hr
  have hl₀ : l ≫ ofOverMap (kernelPair p he.rep).t = α := by
    apply sqA.hom_ext
    · rw [Category.assoc, hb₀, ← Category.assoc, sqB.lift_fst,
        P.isKernelPair_etaleQuotientMap.lift_fst]
    · simpa only [Category.assoc] using sqB.lift_snd r (α ≫ p ≫ U.hom) hr
  have hl₁ : l ≫ ofOverMap (kernelPair p he.rep).s = β := by
    apply sqA.hom_ext
    · rw [Category.assoc, hb₁, ← Category.assoc, sqB.lift_fst,
        P.isKernelPair_etaleQuotientMap.lift_snd]
    · calc
        (l ≫ ofOverMap (kernelPair p he.rep).s) ≫ (p ≫ U.hom) =
            (l ≫ ofOverMap (kernelPair p he.rep).t) ≫ (p ≫ U.hom) := by
              simpa only [Category.assoc] using
                congrArg (fun k ↦ l ≫ k ≫ U.hom) sk.w.symm
        _ = α ≫ (p ≫ U.hom) := by rw [hl₀]
        _ = β ≫ (p ≫ U.hom) := by
          rw [← hx, ← Category.assoc, skH.w, Category.assoc]
  have hw : α ≫ p = β ≫ p := by
    rw [← hl₀, ← hl₁, Category.assoc, sk.w, ← Category.assoc]
  let i := atlasDesc h heH hsH p hw
  have hi : h ≫ i = p := atlasDesc_fac h heH hsH p hw
  have hci : c ≫ i = 𝟙 U.left := by
    apply atlas_hom_ext p he hs
    simpa only [h, Category.assoc, Category.comp_id] using hi
  have hic : i ≫ c = 𝟙 _ := by
    apply atlas_hom_ext h heH hsH
    rw [← Category.assoc, hi, Category.comp_id]
  exact ⟨⟨i, hci, hic⟩⟩

/-- The inverse of the specified comparison, using its named certificate.
No quotient object or arbitrary isomorphism is supplied as input. -/
def etaleQuotientPullbackIso
    (sqA : IsPullback a (p ≫ U.hom) v f)
    (sqB : IsPullback b (ofOverMap (kernelPair p he.rep).t ≫ p ≫ U.hom)
      (ofOverMap P.t ≫ v) f) :
    pullback (P.etaleQuotientDesc v w) f ≅ U.left := by
  letI := etaleQuotientComparison_isIso P v w f U p he hs a ha b hb₀ hb₁ sqA sqB
  exact (asIso (etaleQuotientComparison P v w f U p he hs a ha b hb₀ hb₁)).symm

/-- The inverse comparison recovers the given atlas projection to the quotient. -/
theorem etaleQuotientPullbackIso_atlas_fst
    (sqA : IsPullback a (p ≫ U.hom) v f)
    (sqB : IsPullback b (ofOverMap (kernelPair p he.rep).t ≫ p ≫ U.hom)
      (ofOverMap P.t ≫ v) f) :
    p ≫ (etaleQuotientPullbackIso P v w f U p he hs a ha b hb₀ hb₁ sqA sqB).inv ≫
      pullback.fst (P.etaleQuotientDesc v w) f = a ≫ P.etaleQuotientMap :=
  etaleQuotientComparison_atlas_fst P v w f U p he hs a ha b hb₀ hb₁

/-- The comparison is also compatible with the projection to `X`. -/
theorem etaleQuotientPullbackIso_over
    (sqA : IsPullback a (p ≫ U.hom) v f)
    (sqB : IsPullback b (ofOverMap (kernelPair p he.rep).t ≫ p ≫ U.hom)
      (ofOverMap P.t ≫ v) f) :
    (etaleQuotientPullbackIso P v w f U p he hs a ha b hb₀ hb₁ sqA sqB).hom ≫
      U.hom = pullback.snd (P.etaleQuotientDesc v w) f := by
  let e := etaleQuotientPullbackIso P v w f U p he hs a ha b hb₀ hb₁ sqA sqB
  have h : e.inv ≫ pullback.snd (P.etaleQuotientDesc v w) f = U.hom :=
    etaleQuotientComparison_snd P v w f U p he hs a ha b hb₀ hb₁
  rw [← h, ← Category.assoc, e.hom_inv_id, Category.id_comp]

include w hs ha hb₀ hb₁ in
/-- The actual quotient of a descended relation, with its étale structural
map and the comparison compatible with the specified atlas and with `X`.
The only inverse used is that of `etaleQuotientComparison`. -/
theorem exists_etaleQuotient_descent [Etale v]
    (sqA : IsPullback a (p ≫ U.hom) v f)
    (sqB : IsPullback b (ofOverMap (kernelPair p he.rep).t ≫ p ≫ U.hom)
      (ofOverMap P.t ≫ v) f) :
    ∃ q : P.etaleQuotientSpace ⟶ Y, Etale q ∧ P.etaleQuotientMap ≫ q = v ∧
      ∃ e : pullback q f ≅ U.left,
        p ≫ e.inv ≫ pullback.fst q f = a ≫ P.etaleQuotientMap ∧
        e.hom ≫ U.hom = pullback.snd q f := by
  exact ⟨P.etaleQuotientDesc v w, etaleQuotientDesc_etale P v w,
    P.etaleQuotientMap_desc v w,
    etaleQuotientPullbackIso P v w f U p he hs a ha b hb₀ hb₁ sqA sqB,
    etaleQuotientPullbackIso_atlas_fst P v w f U p he hs a ha b hb₀ hb₁ sqA sqB,
    etaleQuotientPullbackIso_over P v w f U p he hs a ha b hb₀ hb₁ sqA sqB⟩

end QuotientComparison

/-- Reindex a specified represented kernel pair to the canonical represented
kernel pair used by the quotient comparison. Both projection equations and
the Cartesian square over `X` are retained. All witnesses stay in Prop. -/
theorem exists_reindexed_kernelPair
    {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {T R B : Over S}
    (p : ofOver T ⟶ Z)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (r₀ r₁ : ofOver R ⟶ ofOver T) (sr : IsKernelPair p r₀ r₁)
    (z : Z ⟶ X) (f : X ⟶ Y) (d : ofOver R ⟶ ofOver B)
    (v : ofOver B ⟶ Y) (sq : IsPullback d (r₀ ≫ p ≫ z) v f) :
    ∃ k : ofOver (kernelPair p he.rep).left ⟶ ofOver R,
      IsIso k ∧
      k ≫ r₀ = ofOverMap (kernelPair p he.rep).t ∧
      k ≫ r₁ = ofOverMap (kernelPair p he.rep).s ∧
      IsPullback (k ≫ d) (ofOverMap (kernelPair p he.rep).t ≫ p ≫ z) v f := by
  have sk : IsKernelPair p (ofOverMap (kernelPair p he.rep).t)
      (ofOverMap (kernelPair p he.rep).s) :=
    nativeSquareOfPresheaf (isKernelPair p he.rep)
  let e := sk.isoIsPullback _ _ sr
  have h₀ : e.hom ≫ r₀ = ofOverMap (kernelPair p he.rep).t :=
    sk.isoIsPullback_hom_fst _ _ sr
  have h₁ : e.hom ≫ r₁ = ofOverMap (kernelPair p he.rep).s :=
    sk.isoIsPullback_hom_snd _ _ sr
  refine ⟨e.hom, inferInstance, h₀, h₁, ?_⟩
  have top : IsPullback e.hom (ofOverMap (kernelPair p he.rep).t ≫ p ≫ z)
      (r₀ ≫ p ≫ z) (𝟙 X) := IsPullback.of_horiz_isIso ⟨by
        simp only [← Category.assoc, h₀, Category.comp_id]⟩
  simpa only [Category.id_comp] using top.paste_horiz sq

/-- A native equivalence relation between represented spaces is an equivalence
relation between the representing schemes. All three operations are recovered
by the fully faithful Yoneda embedding. -/
theorem schemeRelation_of_native {S : Scheme.{u}} {R V : Over S} (t s : R ⟶ V)
    (h : IsEquivalenceRelation (ofOverMap t) (ofOverMap s)) :
    IsEquivalenceRelation t s := by
  obtain ⟨e⟩ := h.nonempty_equivalenceRelation
  let k := IsPullback.of_isLimit e.isLimit
  have sq : IsPullback (ofOverMap (pullback.fst s t)) (ofOverMap (pullback.snd s t))
      (ofOverMap s) (ofOverMap t) :=
    nativeSquareOfPresheaf ((IsPullback.of_hasPullback s t).map yoneda)
  let l := k.lift (ofOverMap (pullback.fst s t)) (ofOverMap (pullback.snd s t)) sq.w
  have ht : (l ≫ e.t) ≫ ofOverMap t = ofOverMap (pullback.fst s t) ≫ ofOverMap t := by
    rw [Category.assoc, e.transitivity₁, ← Category.assoc, k.lift_fst]
  have hs : (l ≫ e.t) ≫ ofOverMap s = ofOverMap (pullback.snd s t) ≫ ofOverMap s := by
    rw [Category.assoc, e.transitivity₂, ← Category.assoc, k.lift_snd]
  refine ⟨⟨{
    right_cancellation := ?_
    r := yoneda.preimage e.r
    reflexivity₁ := ?_
    reflexivity₂ := ?_
    s := yoneda.preimage e.s
    symmetry₁ := ?_
    symmetry₂ := ?_
    c := pullback.cone s t
    isLimit := pullback.isLimit s t
    t := yoneda.preimage (l ≫ e.t)
    transitivity₁ := ?_
    transitivity₂ := ?_
  }⟩⟩
  · intro A g j hg hj
    apply yoneda.map_injective
    apply e.right_cancellation (ofOverMap g) (ofOverMap j)
    · change yoneda.map g ≫ yoneda.map t = yoneda.map j ≫ yoneda.map t
      rw [← Functor.map_comp, ← Functor.map_comp, hg]
    · change yoneda.map g ≫ yoneda.map s = yoneda.map j ≫ yoneda.map s
      rw [← Functor.map_comp, ← Functor.map_comp, hj]
  · apply yoneda.map_injective
    simp only [Functor.map_comp, yoneda.map_preimage, Functor.map_id]
    change e.r ≫ ofOverMap t = 𝟙 (ofOver V)
    exact e.reflexivity₁
  · apply yoneda.map_injective
    simp only [Functor.map_comp, yoneda.map_preimage, Functor.map_id]
    change e.r ≫ ofOverMap s = 𝟙 (ofOver V)
    exact e.reflexivity₂
  · apply yoneda.map_injective
    simp only [Functor.map_comp, yoneda.map_preimage]
    change e.s ≫ ofOverMap t = ofOverMap s
    exact e.symmetry₁
  · apply yoneda.map_injective
    simp only [Functor.map_comp, yoneda.map_preimage]
    change e.s ≫ ofOverMap s = ofOverMap t
    exact e.symmetry₂
  · apply yoneda.map_injective
    simp only [Functor.map_comp, yoneda.map_preimage]
    change (l ≫ e.t) ≫ ofOverMap t = ofOverMap (pullback.fst s t) ≫ ofOverMap t
    exact ht
  · apply yoneda.map_injective
    simp only [Functor.map_comp, yoneda.map_preimage]
    change (l ≫ e.t) ≫ ofOverMap s = ofOverMap (pullback.snd s t) ≫ ofOverMap s
    exact hs

/-- The scheme relation determined by the two descended arrows of the atlas.
Its scheme and both projections come from Yoneda preimages, not from an
existence theorem for relations or quotients. -/
def descendedSchemeRelation {S : Scheme.{u}} {Y : AlgebraicSpace S}
    {R V : smallEtaleSite Y}
    (t s : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V) :
    Scheme.PreRelation V.left :=
  Scheme.PreRelation.ofHom (prod.lift (yoneda.preimage t.left) (yoneda.preimage s.left))

@[simp]
theorem descendedSchemeRelation_t {S : Scheme.{u}} {Y : AlgebraicSpace S}
    {R V : smallEtaleSite Y}
    (t s : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V) :
    ofOverMap (descendedSchemeRelation t s).t = t.left := by
  change yoneda.map (prod.lift _ _ ≫ prod.fst) = t.left
  rw [prod.lift_fst, yoneda.map_preimage]

@[simp]
theorem descendedSchemeRelation_s {S : Scheme.{u}} {Y : AlgebraicSpace S}
    {R V : smallEtaleSite Y}
    (t s : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V) :
    ofOverMap (descendedSchemeRelation t s).s = s.left := by
  change yoneda.map (prod.lift _ _ ≫ prod.snd) = s.left
  rw [prod.lift_snd, yoneda.map_preimage]

/-- The internal relation descended in the spaces site is an actual scheme
étale equivalence relation, to which `etaleQuotientSpace` applies. -/
theorem descendedSchemeRelation_isEtaleEquivalenceRelation
    {S : Scheme.{u}} {Y : AlgebraicSpace S} {R V : smallEtaleSite Y}
    (t s : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V)
    (h : IsEquivalenceRelation t.left s.left) :
    (descendedSchemeRelation t s).IsEtaleEquivalenceRelation := by
  let P := descendedSchemeRelation t s
  have hp : IsEquivalenceRelation (ofOverMap P.t) (ofOverMap P.s) := by
    simpa only [P, descendedSchemeRelation_t, descendedSchemeRelation_s] using h
  letI : Etale R.hom := R.prop
  letI : Etale V.hom := V.prop
  have et (d : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V)
      (a : R.left ⟶ V.left) (ha : ofOverMap a = d.left) :
      AlgebraicGeometry.Etale a.left := by
    have hd : Etale (ofOverMap a) := by
      rw [ha]
      exact Etale.of_comp_eq R.hom V.hom d.left d.w
    exact MorphismProperty.of_relative_map
      (P := MorphismProperty.over (@AlgebraicGeometry.Etale)) (F := yoneda) (f := a)
      ((SmallEtale.etale_iff (ofOverMap a)).mp hd)
  exact ⟨schemeRelation_of_native P.t P.s hp,
    et t P.t (descendedSchemeRelation_t t s), et s P.s (descendedSchemeRelation_s t s)⟩

/-- The two scheme projections agree over `Y`, as required for the structural
map from the actual quotient. -/
theorem descendedSchemeRelation_over {S : Scheme.{u}} {Y : AlgebraicSpace S}
    {R V : smallEtaleSite Y}
    (t s : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V) :
    ofOverMap (descendedSchemeRelation t s).t ≫ V.hom =
      ofOverMap (descendedSchemeRelation t s).s ≫ V.hom := by
  rw [descendedSchemeRelation_t, descendedSchemeRelation_s]
  exact t.w.trans s.w.symm

/-- Apply the retained relation-reflection theorem to obtain the actual
scheme quotient and its étale map to `Y`. All witnesses stay inside Prop. -/
theorem exists_descendedSchemeQuotient
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {R V : smallEtaleSite Y}
    (t s : (smallEtaleToSpaces Y).obj R ⟶ (smallEtaleToSpaces Y).obj V)
    (h : IsEquivalenceRelation ((spacesEtalePullback f).map t).left
      ((spacesEtalePullback f).map s).left) :
    ∃ hP : (descendedSchemeRelation t s).IsEtaleEquivalenceRelation,
      letI := hP
      ∃ q : (descendedSchemeRelation t s).etaleQuotientSpace ⟶ Y,
        Etale q ∧ (descendedSchemeRelation t s).etaleQuotientMap ≫ q = V.hom := by
  have hP := descendedSchemeRelation_isEtaleEquivalenceRelation t s
    (spacesEtalePullback_reflects_equivalenceRelation f t s h)
  refine ⟨hP, ?_⟩
  letI := hP
  letI : Etale V.hom := V.prop
  exact ⟨(descendedSchemeRelation t s).etaleQuotientDesc V.hom (descendedSchemeRelation_over t s),
    etaleQuotientDesc_etale _ _ _, (descendedSchemeRelation t s).etaleQuotientMap_desc _ _⟩

/-- The specified descended atlas and twofold intersection give the actual
quotient, its étale structural map, and its base-change comparison. The atlas
projection is retained in the conclusion; no arbitrary quotient is chosen. -/
theorem exists_descended_atlas_quotient
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (U : spacesEtaleSite X) {T R : smallEtaleSite X}
    (p : (smallEtaleToSpaces X).obj T ⟶ U)
    (r₀ r₁ : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T)
    [Etale p.left] [Surjective p.left]
    (sr : IsKernelPair p.left r₀.left r₁.left)
    {V B : smallEtaleSite Y}
    (a : T.left ⟶ V.left) (b : R.left ⟶ B.left)
    (eT : (smallEtaleToSpaces X).obj T ≅
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V))
    (eR : (smallEtaleToSpaces X).obj R ≅
      (spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj B))
    (t s : (smallEtaleToSpaces Y).obj B ⟶ (smallEtaleToSpaces Y).obj V)
    (ha : eT.hom.left ≫ pullback.fst V.hom f = ofOverMap a)
    (hb : eR.hom.left ≫ pullback.fst B.hom f = ofOverMap b)
    (ht : eR.hom ≫ (spacesEtalePullback f).map t = r₀ ≫ eT.hom)
    (hs : eR.hom ≫ (spacesEtalePullback f).map s = r₁ ≫ eT.hom) :
    ∃ hP : (descendedSchemeRelation t s).IsEtaleEquivalenceRelation,
      letI := hP
      ∃ q : (descendedSchemeRelation t s).etaleQuotientSpace ⟶ Y,
        Etale q ∧ (descendedSchemeRelation t s).etaleQuotientMap ≫ q = V.hom ∧
        ∃ e : pullback q f ≅ U.left,
          p.left ≫ e.inv ≫ pullback.fst q f =
            ofOverMap a ≫ (descendedSchemeRelation t s).etaleQuotientMap ∧
          e.hom ≫ U.hom = pullback.snd q f := by
  let cT : ofOver T.left ≅ pullback V.hom f :=
    { hom := eT.hom.left
      inv := eT.inv.left
      hom_inv_id := congrArg (fun k ↦ k.left) eT.hom_inv_id
      inv_hom_id := congrArg (fun k ↦ k.left) eT.inv_hom_id }
  let cR : ofOver R.left ≅ pullback B.hom f :=
    { hom := eR.hom.left
      inv := eR.inv.left
      hom_inv_id := congrArg (fun k ↦ k.left) eR.hom_inv_id
      inv_hom_id := congrArg (fun k ↦ k.left) eR.inv_hom_id }
  have ht' : cR.hom ≫ ((spacesEtalePullback f).map t).left = r₀.left ≫ cT.hom :=
    congrArg (fun k ↦ k.left) ht
  have hs' : cR.hom ≫ ((spacesEtalePullback f).map s).left = r₁.left ≫ cT.hom :=
    congrArg (fun k ↦ k.left) hs
  have kp : IsKernelPair (cT.inv ≫ p.left)
      ((spacesEtalePullback f).map t).left ((spacesEtalePullback f).map s).left := by
    apply sr.of_iso cR cT cT (Iso.refl U.left)
    · simpa only [Category.comp_id] using ht'.symm
    · simpa only [Category.comp_id] using hs'.symm
    · simp
    · simp
  have hrel := (IsKernelPair.equivalenceRelation _ _ _ (pullback.isLimit _ _) kp).isEquivalenceRelation
  obtain ⟨hP, hQ⟩ := exists_descendedSchemeQuotient f t s hrel
  refine ⟨hP, ?_⟩
  letI := hP
  obtain ⟨q, hq, hfac⟩ := hQ
  let P := descendedSchemeRelation t s
  have hpw : p.left ≫ U.hom = T.hom := p.w
  have hrw : r₀.left ≫ T.hom = R.hom := r₀.w
  have hTx : cT.hom ≫ pullback.snd V.hom f = p.left ≫ U.hom :=
    eT.hom.w.trans hpw.symm
  have hRx : cR.hom ≫ pullback.snd B.hom f = R.hom := eR.hom.w
  have sqA : IsPullback (ofOverMap a) (p.left ≫ U.hom) V.hom f := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ cT ha hTx
    rw [← ha, Category.assoc, pullback.condition, ← Category.assoc, hTx]
  have sqR : IsPullback (ofOverMap b) (r₀.left ≫ p.left ≫ U.hom) B.hom f := by
    have hw : r₀.left ≫ p.left ≫ U.hom = R.hom := by rw [hpw, hrw]
    rw [hw]
    exact IsPullback.of_iso_pullback ⟨by
      rw [← hb, Category.assoc, pullback.condition, ← Category.assoc, hRx]⟩
      cR hb hRx
  have hc (d : (smallEtaleToSpaces Y).obj B ⟶ (smallEtaleToSpaces Y).obj V)
      (r : (smallEtaleToSpaces X).obj R ⟶ (smallEtaleToSpaces X).obj T)
      (hr : cR.hom ≫ ((spacesEtalePullback f).map d).left = r.left ≫ cT.hom) :
      r.left ≫ ofOverMap a = ofOverMap b ≫ d.left := by
    have hd : ((spacesEtalePullback f).map d).left ≫ pullback.fst V.hom f =
        pullback.fst B.hom f ≫ d.left := (map_isPullback f d).w
    rw [← ha, ← Category.assoc, ← hr, Category.assoc,
      hd, ← Category.assoc, hb]
  have he := (SmallEtale.etale_iff p.left).mp (inferInstance : Etale p.left)
  have hsurj := atlas_locallySurjective_of_etale_surjective p.left
  obtain ⟨k, _, hk₀, hk₁, sqB⟩ :=
    exists_reindexed_kernelPair p.left he r₀.left r₁.left sr U.hom f (ofOverMap b) B.hom sqR
  have hb₀ : ofOverMap (kernelPair p.left he.rep).t ≫ ofOverMap a =
      (k ≫ ofOverMap b) ≫ ofOverMap P.t := by
    rw [← hk₀, Category.assoc, hc t r₀ ht', ← Category.assoc, descendedSchemeRelation_t]
  have hb₁ : ofOverMap (kernelPair p.left he.rep).s ≫ ofOverMap a =
      (k ≫ ofOverMap b) ≫ ofOverMap P.s := by
    rw [← hk₁, Category.assoc, hc s r₁ hs', ← Category.assoc, descendedSchemeRelation_s]
  have sqB' : IsPullback (k ≫ ofOverMap b)
      (ofOverMap (kernelPair p.left he.rep).t ≫ p.left ≫ U.hom)
      (ofOverMap P.t ≫ V.hom) f := by
    have htw : t.left ≫ V.hom = B.hom := t.w
    simpa only [P, descendedSchemeRelation_t, htw] using sqB
  letI : Etale V.hom := V.prop
  obtain ⟨q', hq', hfac', e, he₀, he₁⟩ :=
    exists_etaleQuotient_descent P V.hom (descendedSchemeRelation_over t s)
    f U p.left he hsurj (ofOverMap a) sqA.w (k ≫ ofOverMap b) hb₀ hb₁ sqA sqB'
  have hqq : q' = q :=
    (exists_desc_etaleQuotient P V.hom (descendedSchemeRelation_over t s)).unique hfac' hfac
  subst q'
  exact ⟨q, hq, hfac, e, he₀, he₁⟩

/-- End-to-end atlas descent for Tag 05ZH: the descended scheme relation is
quotiented by the existing étale quotient, and its base change recovers `U`
with the specified atlas projection. -/
theorem exists_etaleQuotient_descent_of_atlas
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    (U : spacesEtaleSite X) :
    ∃ (T : smallEtaleSite X) (p : (smallEtaleToSpaces X).obj T ⟶ U)
      (V B : smallEtaleSite Y) (a : T.left ⟶ V.left)
      (t s : (smallEtaleToSpaces Y).obj B ⟶ (smallEtaleToSpaces Y).obj V),
      Etale p.left ∧ Surjective p.left ∧
      ∃ hP : (descendedSchemeRelation t s).IsEtaleEquivalenceRelation,
        letI := hP
        ∃ q : (descendedSchemeRelation t s).etaleQuotientSpace ⟶ Y,
          Etale q ∧ (descendedSchemeRelation t s).etaleQuotientMap ≫ q = V.hom ∧
          ∃ e : pullback q f ≅ U.left,
            p.left ≫ e.inv ≫ pullback.fst q f =
              ofOverMap a ≫ (descendedSchemeRelation t s).etaleQuotientMap ∧
            e.hom ≫ U.hom = pullback.snd q f := by
  obtain ⟨W, XW, w, x, g, hw, hsw, sq, hg, T, R, p, r₀, r₁, hp, hsp, sr,
    a₀, aR, ha₀, haR, hax, haRx, V, B, v, vR, a, b, hv, hvR,
    hvw, hvRw, eT, eR, t, s, ha, hb, heT, heR, ht, hs⟩ := exists_descended_atlas_pair f U
  letI := hp
  letI := hsp
  exact ⟨T, p, V, B, a, t, s, hp, hsp,
    exists_descended_atlas_quotient f U p r₀ r₁ sr a b eT eR t s ha hb ht hs⟩

/-- Every spaces-étale object over `X` is isomorphic to the pullback of an
object over `Y`.  The witness is the actual étale quotient produced by the
atlas descent above; the comparison is the retained pullback isomorphism. -/
theorem spacesEtalePullback_essSurj
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (spacesEtalePullback f).EssSurj where
  mem_essImage U := by
    obtain ⟨T, p, V, B, a, t, s, hp, hsp, hQ⟩ :=
      exists_etaleQuotient_descent_of_atlas f U
    obtain ⟨hP, hQ⟩ := hQ
    letI := hp
    letI := hsp
    letI := hP
    obtain ⟨q, hq, hfac, e, he₀, he₁⟩ := hQ
    letI : AlgebraicGeometry.AlgebraicSpace.Etale q := hq
    let Q : spacesEtaleSite Y :=
      MorphismProperty.Over.mk (P := (@AlgebraicGeometry.AlgebraicSpace.Etale S)) ⊤ q hq
    refine ⟨Q, ⟨MorphismProperty.Over.isoMk e he₁⟩⟩

end EtalePullbackDescent

end AlgebraicGeometry.AlgebraicSpace

