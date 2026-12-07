module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Trivialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Coproduct
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Finite colimits of finite étale schemes

Finite coproducts are the actual disjoint unions of schemes. The coequalizer
of `a, b : Z ⟶ Y` is obtained by gluing spectra of the literal equalizer
subrings of the section maps on affine opens of the base. Its quotient map
and its universal descent maps are constructed on those same charts.

The affine transition pullbacks use the native flat base-change theorem for
ring equalizers. `PullbackSections` extends the comparison to arbitrary flat
maps of affine schemes. `FrameSplitting` pulls the geometric-frame evaluation
to further bases, and `CommonSplitting` refines the two frame covers by the
open loci on which both branch maps are fixed. `SplitEqualizer` gives the
explicit quotient function algebra on these charts.
`Coequalizer.splitChartRingIso` applies the computation to the original
literal equalizer rings used in the gluing construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}}

section Coproducts

variable {ι : Type u} [Finite ι] (Y : ι → FiniteEtale X)

/-- The finite disjoint union, with its actual structural morphism. -/
def coproduct : FiniteEtale X :=
  MorphismProperty.Over.mk _ (Sigma.desc (fun i ↦ (Y i).hom))
    ⟨finite_sigma_desc _ (fun i ↦ (Y i).prop.1),
      IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i ↦ (Y i).prop.2)⟩

/-- The inclusions of the actual scheme disjoint union. -/
def coproductι (i : ι) : Y i ⟶ coproduct Y :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i ↦ (Y i).left) i) (by
    exact Sigma.ι_desc (fun i ↦ (Y i).hom) i)

/-- Descend a finite family of maps by the native scheme coproduct operation. -/
def coproductDesc {W : FiniteEtale X} (f : ∀ i, Y i ⟶ W) : coproduct Y ⟶ W :=
  MorphismProperty.Over.homMk (Sigma.desc (fun i ↦ (f i).left)) (by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun i ↦ (Y i).left) i ≫
      Sigma.desc (fun i ↦ (f i).left) ≫ W.hom =
      Sigma.ι (fun i ↦ (Y i).left) i ≫ Sigma.desc (fun i ↦ (Y i).hom)
    simpa only [← Category.assoc, Sigma.ι_desc] using MorphismProperty.Over.w (f i))

/-- Each summand inclusion computes the explicit coproduct descent. -/
@[reassoc (attr := simp)]
theorem coproductι_desc {W : FiniteEtale X} (f : ∀ i, Y i ⟶ W) (i : ι) :
    coproductι Y i ≫ coproductDesc Y f = f i := by
  apply MorphismProperty.Over.Hom.ext
  exact Sigma.ι_desc _ i

/-- The actual finite coproduct cocone. -/
def coproductCofan : Cofan Y :=
  Cofan.mk (coproduct Y) (coproductι Y)

/-- The universal desc is the native disjoint-union desc. -/
def coproductIsColimit : IsColimit (coproductCofan Y) :=
  Cofan.IsColimit.mk _ (fun c ↦ coproductDesc Y c.inj)
    (by
      intro c i
      apply MorphismProperty.Over.Hom.ext
      exact Sigma.ι_desc _ i)
    (by
      intro c m hm
      apply MorphismProperty.Over.Hom.ext
      apply Sigma.hom_ext
      intro i
      have hi := congrArg (fun f ↦ f.left) (hm i)
      change Sigma.ι (fun i ↦ (Y i).left) i ≫ m.left = (c.inj i).left at hi
      change Sigma.ι (fun i ↦ (Y i).left) i ≫ m.left =
        Sigma.ι (fun i ↦ (Y i).left) i ≫ Sigma.desc (fun i ↦ (c.inj i).left)
      rw [Sigma.ι_desc]
      exact hi)

/-- Finite étale schemes have finite coproducts given by disjoint unions. -/
instance hasFiniteCoproducts : HasFiniteCoproducts (FiniteEtale X) where
  out n :=
    { has_colimit := fun F ↦ by
        let family : ULift.{u} (Fin n) → FiniteEtale X := fun i ↦ F.obj ⟨i.down⟩
        let c : Cocone F :=
          { pt := coproduct family
            ι :=
              { app := fun i ↦ coproductι family ⟨i.as⟩
                naturality := by
                  intro i j f
                  obtain rfl := IsDiscrete.eq_of_hom f
                  simp } }
        let hc : IsColimit c :=
          { desc := fun t ↦ coproductDesc family (fun i ↦ t.ι.app ⟨i.down⟩)
            fac := by
              intro t i
              apply MorphismProperty.Over.Hom.ext
              exact Sigma.ι_desc _ _
            uniq := by
              intro t m hm
              apply MorphismProperty.Over.Hom.ext
              apply Sigma.hom_ext
              intro i
              have hi := congrArg (fun f ↦ f.left) (hm ⟨i.down⟩)
              change Sigma.ι (fun i ↦ (family i).left) i ≫ m.left =
                (t.ι.app ⟨i.down⟩).left at hi
              change Sigma.ι (fun i ↦ (family i).left) i ≫ m.left =
                Sigma.ι (fun i ↦ (family i).left) i ≫
                  Sigma.desc (fun i ↦ (t.ι.app ⟨i.down⟩).left)
              rw [Sigma.ι_desc]
              exact hi }
        exact ⟨⟨c, hc⟩⟩ }

end Coproducts

namespace SplitFunctions

/-!  A finite split model for a parallel pair.  The source indices `I` and
 target indices `T` are kept separate: a parallel pair of maps between split
 finite covers is represented by two explicit branch maps `α, β : I → T`.
 The quotient below is the equivalence relation generated by those branch
 identifications, so no representative or inverse is selected. -/

variable {R : Type u} [CommRing R] {I T : Type u}

/-- The elementary relation generated by the two fixed branch maps. -/
def generatingRelation (α β : I → T) (x y : T) : Prop :=
  ∃ i, x = α i ∧ y = β i

/-- The canonical equivalence relation generated by the branch identifications. -/
def quotientSetoid (α β : I → T) : Setoid T :=
  Relation.EqvGen.setoid (generatingRelation α β)

/-- The coequalizer set of branch indices. -/
abbrev quotientIndex (α β : I → T) := Quotient (quotientSetoid α β)

/-- Literal equalizer functions on the target branch set. -/
def equalizerSubring (α β : I → T) : Subring (T → R) where
  carrier := {f | ∀ i, f (α i) = f (β i)}
  zero_mem' := by
    intro i
    simp
  one_mem' := by
    intro i
    simp
  add_mem' := by
    intro f g hf hg i
    simp [hf i, hg i]
  mul_mem' := by
    intro f g hf hg i
    simp [hf i, hg i]
  neg_mem' := by
    intro f hf i
    simp [hf i]

/-- The literal equalizer function algebra as a commutative ring object. -/
def equalizerRing (α β : I → T) : CommRingCat :=
  CommRingCat.of (equalizerSubring (R := R) α β)

/-- Functions on the finite-index coequalizer. -/
def coequalizerFunctionRing (α β : I → T) : CommRingCat :=
  CommRingCat.of (quotientIndex α β → R)

/-- Precomposition is the function-algebra map attached to a branch map. -/
def precompositionHom (γ : I → T) : (T → R) →+* (I → R) where
  toFun f := f ∘ γ
  map_one' := by
    rfl
  map_mul' := by
    intro f g
    rfl
  map_zero' := by
    rfl
  map_add' := by
    intro f g
    rfl

/-- The displayed subring is literally the equalizer locus of the two
precomposition maps. -/
theorem equalizerSubring_mem_iff (α β : I → T) (f : T → R) :
    f ∈ equalizerSubring (R := R) α β ↔
      precompositionHom α f = precompositionHom β f := by
  constructor
  · intro hf
    funext i
    exact hf i
  · intro hf i
    exact congrFun hf i

omit [CommRing R] in
/-- An equalizing function is constant along the generated equivalence relation. -/
theorem compatible (α β : I → T) (f : T → R)
    (hf : ∀ i, f (α i) = f (β i)) :
    ∀ x y, Relation.EqvGen (generatingRelation α β) x y → f x = f y := by
  intro x y h
  induction h with
  | rel x y h =>
      obtain ⟨i, rfl, rfl⟩ := h
      exact hf i
  | refl x =>
      rfl
  | symm x y h ih =>
      exact Eq.symm ih
  | trans x y z h₁ h₂ ih₁ ih₂ =>
      exact Eq.trans ih₁ ih₂

/-- The canonical quotient map on branch indices. -/
def quotientMk (α β : I → T) : T → quotientIndex α β :=
  fun t ↦ Quotient.mk (quotientSetoid α β) t

/-- Descend an equalizing function to the canonical quotient. -/
def liftToCoequalizer (α β : I → T) (f : T → R)
    (hf : ∀ i, f (α i) = f (β i)) : quotientIndex α β → R :=
  Quotient.lift f (compatible α β f hf)

/-- The explicit map from the literal equalizer algebra to quotient functions. -/
def equalizerToCoequalizerHom (α β : I → T) :
    equalizerSubring (R := R) α β →+* (quotientIndex α β → R) where
  toFun f := liftToCoequalizer α β (f : T → R) f.property
  map_one' := by
    funext q
    exact Quotient.inductionOn' q (fun t ↦ rfl)
  map_mul' := by
    intro f g
    funext q
    exact Quotient.inductionOn' q (fun t ↦ rfl)
  map_zero' := by
    funext q
    exact Quotient.inductionOn' q (fun t ↦ rfl)
  map_add' := by
    intro f g
    funext q
    exact Quotient.inductionOn' q (fun t ↦ rfl)

/-- The explicit pullback map from quotient functions to equalizing functions. -/
def coequalizerToEqualizerHom (α β : I → T) :
    (quotientIndex α β → R) →+* equalizerSubring (R := R) α β where
  toFun f :=
    ⟨f ∘ quotientMk α β, by
      intro i
      apply congrArg f
      apply Quot.sound
      exact Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩⟩
  map_one' := by
    rfl
  map_mul' := by
    intro f g
    rfl
  map_zero' := by
    rfl
  map_add' := by
    intro f g
    rfl

/-- The equalizer-to-quotient map as a categorical morphism. -/
def equalizerToCoequalizer (α β : I → T) :
    equalizerRing (R := R) α β ⟶ coequalizerFunctionRing (R := R) α β :=
  CommRingCat.ofHom (equalizerToCoequalizerHom α β)

/-- The quotient-to-equalizer map as a categorical morphism. -/
def coequalizerToEqualizer (α β : I → T) :
    coequalizerFunctionRing (R := R) α β ⟶ equalizerRing (R := R) α β :=
  CommRingCat.ofHom (coequalizerToEqualizerHom α β)

/-- The literal inclusion of the equalizer subring into all branch functions. -/
def equalizerInclusion (α β : I → T) :
    equalizerRing (R := R) α β ⟶ CommRingCat.of (T → R) :=
  CommRingCat.ofHom
    { toFun := fun f ↦ (f : T → R)
      map_one' := by rfl
      map_mul' := by intro f g; rfl
      map_zero' := by rfl
      map_add' := by intro f g; rfl }

/-- Computation of the descended function on a branch representative. -/
theorem equalizerToCoequalizer_apply (α β : I → T)
    (f : equalizerSubring (R := R) α β) (t : T) :
    equalizerToCoequalizerHom α β f (Quotient.mk (quotientSetoid α β) t) =
      (f : T → R) t := rfl

/-- Computation of the pulled-back quotient function. -/
theorem coequalizerToEqualizer_apply (α β : I → T)
    (f : quotientIndex α β → R) (t : T) :
    (coequalizerToEqualizerHom (R := R) α β f).val t = f (quotientMk α β t) := rfl

/-- The literal equalizer inclusion is the underlying function inclusion. -/
theorem equalizerInclusion_apply (α β : I → T)
    (f : equalizerSubring (R := R) α β) (t : T) :
    (equalizerInclusion (R := R) α β).hom f t = (f : T → R) t := rfl

/-- The two explicit maps are inverse in the equalizer direction. -/
theorem equalizerToCoequalizer_leftInverse (α β : I → T) :
    equalizerToCoequalizer (R := R) α β ≫ coequalizerToEqualizer α β = 𝟙 _ := by
  ext f
  apply Subtype.ext
  funext t
  rfl

/-- The two explicit maps are inverse in the quotient direction. -/
theorem equalizerToCoequalizer_rightInverse (α β : I → T) :
    coequalizerToEqualizer (R := R) α β ≫ equalizerToCoequalizer α β = 𝟙 _ := by
  ext f
  funext q
  exact Quotient.inductionOn' q (fun t ↦ rfl)

/-- The canonical split equalizer/coequalizer ring isomorphism. -/
def equalizerCoequalizerIso (α β : I → T) :
    equalizerRing (R := R) α β ≅ coequalizerFunctionRing (R := R) α β where
  hom := equalizerToCoequalizer α β
  inv := coequalizerToEqualizer α β
  hom_inv_id := equalizerToCoequalizer_leftInverse α β
  inv_hom_id := equalizerToCoequalizer_rightInverse α β

/-- With no relation indices the literal equalizer is the full function ring;
the constructions above therefore also cover the empty-index case. -/
theorem equalizerSubring_empty (α β : ULift.{u} (Fin 0) → T) :
    equalizerSubring (R := R) α β = ⊤ := by
  ext f
  simp [equalizerSubring]

/-- A finite-limit preserving base-change functor compares the literal
equalizer fork with the equalizer after base change.  This is stated for an
arbitrary `Under` functor so the affine flat base changes below are instances
of the same comparison, rather than a separate argument tied to open-set
inclusions. -/
def preservedEqualizerIsLimit {R S : CommRingCat} (F : Under R ⥤ Under S)
    [PreservesFiniteLimits F] {A B : Under R} (f g : A ⟶ B) :
    IsLimit (F.mapCone (CommRingCat.Under.equalizerFork f g)) :=
  isLimitOfPreserves F (CommRingCat.Under.equalizerForkIsLimit f g)

end SplitFunctions

namespace PullbackSections

/-! Sections of the actual scheme pullbacks. Affineness gives the ring
pushouts; flatness is used only for the equalizer comparison. -/

variable {X S : Scheme.{u}} (g : S ⟶ X)
variable {W W' : X.FiniteEtale}

/-- The section algebra of the actual pullback along `g`. -/
def algebra (W : X.FiniteEtale) : Under Γ(S, ⊤) :=
  Under.mk (pullback.snd W.hom g).appTop

/-- The map between scheme pullbacks induced by a morphism over the base. -/
def pullbackHom (f : W ⟶ W') : pullback W.hom g ⟶ pullback W'.hom g :=
  pullback.lift (pullback.fst W.hom g ≫ f.left) (pullback.snd W.hom g)
    (by simp [Category.assoc, pullback.condition])
@[reassoc (attr := simp)] theorem pullbackHom_fst (f : W ⟶ W') :
    pullbackHom g f ≫ pullback.fst W'.hom g = pullback.fst W.hom g ≫ f.left :=
  pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem pullbackHom_snd (f : W ⟶ W') :
    pullbackHom g f ≫ pullback.snd W'.hom g = pullback.snd W.hom g :=
  pullback.lift_snd _ _ _
/-- The corresponding contravariant map on the pullback section algebras. -/
def map (f : W ⟶ W') : algebra g W' ⟶ algebra g W :=
  Under.homMk (pullbackHom g f).appTop (by
    change (pullback.snd W'.hom g).appTop ≫ _ = (pullback.snd W.hom g).appTop
    rw [← Scheme.Hom.comp_appTop, pullbackHom_snd])
variable [IsAffine X] [IsAffine S]

/-- The actual affine scheme pullback gives the pushout of section rings. -/
theorem sectionPushout (W : X.FiniteEtale) :
    IsPushout W.hom.appTop g.appTop (pullback.fst W.hom g).appTop
      (pullback.snd W.hom g).appTop := by
  letI : IsFinite W.hom := W.prop.1
  letI : IsAffine W.left := @isAffine_of_isAffineHom W.left X W.hom inferInstance inferInstance
  exact @isPushout_appTop_of_isPullback W.left S X (pullback W.hom g)
    (pullback.fst W.hom g) (pullback.snd W.hom g) W.hom g
    inferInstance inferInstance inferInstance (IsPullback.of_hasPullback W.hom g)
/-- Both directions are the native pushout maps of the affine pullback square. -/
def sectionBaseChangeIso (W : X.FiniteEtale) :
    (Under.pushout g.appTop).obj (Under.mk W.hom.appTop) ≅ algebra g W :=
  Under.isoMk (sectionPushout g W).isoPushout.symm (sectionPushout g W).inr_isoPushout_inv

/-- The section-algebra map before changing the base. -/
def originalMap (f : W ⟶ W') : Under.mk W'.hom.appTop ⟶ Under.mk W.hom.appTop :=
  Under.homMk f.left.appTop (by
    change W'.hom.appTop ≫ f.left.appTop = W.hom.appTop
    rw [← Scheme.Hom.comp_appTop, MorphismProperty.Over.w])
/-- The section comparisons commute with every original morphism. -/
theorem sectionBaseChangeIso_naturality (f : W ⟶ W') :
    (Under.pushout g.appTop).map (originalMap f) ≫ (sectionBaseChangeIso g W).hom =
      (sectionBaseChangeIso g W').hom ≫ map g f := by
  ext : 1
  change pushout.desc (f.left.appTop ≫ pushout.inl _ _) (pushout.inr _ _) _ ≫
    (sectionPushout g W).isoPushout.inv = (sectionPushout g W').isoPushout.inv ≫ (map g f).right
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, Category.assoc, (sectionPushout g W).inl_isoPushout_inv,
      ← Category.assoc, (sectionPushout g W').inl_isoPushout_inv]
    change f.left.appTop ≫ (pullback.fst W.hom g).appTop =
      (pullback.fst W'.hom g).appTop ≫
        (pullback.lift (pullback.fst W.hom g ≫ f.left)
          (pullback.snd W.hom g) (by simp [Category.assoc, pullback.condition])).appTop
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.lift_fst]
  · rw [pushout.inr_desc_assoc, (sectionPushout g W).inr_isoPushout_inv,
      ← Category.assoc, (sectionPushout g W').inr_isoPushout_inv]
    exact (map g f).w.symm
/-- The actual section comparisons identify the two parallel-arrow diagrams. -/
def baseChangedDiagramIso {Z Y : X.FiniteEtale} (a b : Z ⟶ Y) :
    parallelPair (originalMap a) (originalMap b) ⋙ Under.pushout g.appTop ≅
      parallelPair (map g a) (map g b) :=
  parallelPairIsoMk (sectionBaseChangeIso g Y) (sectionBaseChangeIso g Z) (sectionBaseChangeIso_naturality g a) (sectionBaseChangeIso_naturality g b)
/-- Flat affine base change identifies the native literal equalizer algebras. -/
def algebraBaseChangeIso [Flat g] {Z Y : X.FiniteEtale} (a b : Z ⟶ Y) :
    (Under.pushout g.appTop).obj
      (CommRingCat.Under.equalizerFork (originalMap a) (originalMap b)).pt ≅
      (CommRingCat.Under.equalizerFork (map g a) (map g b)).pt := by
  letI : PreservesFiniteLimits (Under.pushout g.appTop) :=
    CommRingCat.Under.preservesFiniteLimits_of_flat _ g.flat_appTop
  exact IsLimit.conePointsIsoOfNatIso
    (isLimitOfPreserves _ (CommRingCat.Under.equalizerForkIsLimit (originalMap a) (originalMap b)))
    (CommRingCat.Under.equalizerForkIsLimit (map g a) (map g b))
    (baseChangedDiagramIso g a b)
/-- The equalizer comparison respects the specified inclusion. -/
theorem algebraBaseChangeIso_hom_inclusion [Flat g] {Z Y : X.FiniteEtale} (a b : Z ⟶ Y) :
    (algebraBaseChangeIso g a b).hom ≫ (CommRingCat.Under.equalizerFork (map g a) (map g b)).ι =
      (Under.pushout g.appTop).map (CommRingCat.Under.equalizerFork (originalMap a) (originalMap b)).ι ≫
        (sectionBaseChangeIso g Y).hom := by
  letI : PreservesFiniteLimits (Under.pushout g.appTop) :=
    CommRingCat.Under.preservesFiniteLimits_of_flat _ g.flat_appTop
  exact IsLimit.conePointsIsoOfNatIso_hom_comp
    (isLimitOfPreserves _ (CommRingCat.Under.equalizerForkIsLimit (originalMap a) (originalMap b)))
    (CommRingCat.Under.equalizerForkIsLimit (map g a) (map g b))
    (baseChangedDiagramIso g a b) WalkingParallelPair.zero

/-- The flat equalizer comparison carries the original inclusion to the
pullback of that same inclusion. -/
theorem algebraBaseChangeIso_inl_inclusion [Flat g] {Z Y : X.FiniteEtale} (a b : Z ⟶ Y) :
    pushout.inl (CommRingCat.Under.equalizerFork (originalMap a) (originalMap b)).pt.hom
        g.appTop ≫ (algebraBaseChangeIso g a b).hom.right ≫
          (CommRingCat.Under.equalizerFork (map g a) (map g b)).ι.right =
      (CommRingCat.Under.equalizerFork (originalMap a) (originalMap b)).ι.right ≫
        (pullback.fst Y.hom g).appTop := by
  have h := congrArg (fun f ↦ f.right) (algebraBaseChangeIso_hom_inclusion g a b)
  simp only [Under.comp_right] at h
  rw [h]
  change pushout.inl _ _ ≫
    pushout.desc ((CommRingCat.Under.equalizerFork (originalMap a) (originalMap b)).ι.right ≫
      pushout.inl _ _) (pushout.inr _ _) _ ≫ (sectionPushout g Y).isoPushout.inv = _
  rw [pushout.inl_desc_assoc, Category.assoc, (sectionPushout g Y).inl_isoPushout_inv]
end PullbackSections


namespace PullbackSections
variable {X S S' : Scheme.{u}} (Y : X.FiniteEtale) (g : S ⟶ X) (v : S' ⟶ S)
def toPullback : pullback Y.hom (v ≫ g) ⟶ pullback Y.hom g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ v) (by simp [Category.assoc, pullback.condition])
variable (s : S ⟶ pullback Y.hom g) (hs : s ≫ pullback.snd _ _ = 𝟙 S)
def branchSection : S' ⟶ pullback Y.hom (v ≫ g) :=
  pullback.lift (v ≫ s ≫ pullback.fst _ _) (𝟙 _) (by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc s,
      hs, Category.id_comp, Category.id_comp])
theorem branchSection_isPullback :
    IsPullback (branchSection Y g v s hs) v (toPullback Y g v) s := by
  have hw : branchSection Y g v s hs ≫ toPullback Y g v = v ≫ s := by
    apply pullback.hom_ext
    · simp [branchSection, toPullback, hs, Category.assoc]
    · simpa only [branchSection, toPullback, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc, hs, Category.comp_id] using (Category.id_comp v)
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
  refine PullbackCone.IsLimit.mk hw (fun q ↦ q.fst ≫ pullback.snd _ _) ?_ ?_ ?_
  · intro q
    have hfst := q.condition =≫ pullback.fst Y.hom g
    have hsnd := q.condition =≫ pullback.snd Y.hom g
    have hr : q.fst ≫ pullback.snd _ _ ≫ v = q.snd := by
      simpa [toPullback, Category.assoc, hs] using hsnd
    apply pullback.hom_ext
    · simp only [branchSection, Category.assoc, pullback.lift_fst]
      calc
        _ = q.snd ≫ s ≫ pullback.fst Y.hom g := by
          simpa only [Category.assoc] using
            congrArg (fun l ↦ l ≫ s ≫ pullback.fst Y.hom g) hr
        _ = _ := by
          simpa only [toPullback, Category.assoc, pullback.lift_fst] using hfst.symm
    · simp [branchSection]
  · intro q
    have hsnd := q.condition =≫ pullback.snd Y.hom g
    simpa [toPullback, Category.assoc, hs] using hsnd
  · intro q m hm hn
    have h := hm =≫ pullback.snd Y.hom (v ≫ g)
    simpa [branchSection] using h
end PullbackSections

namespace FrameSplitting

/-! Pullbacks of the existing geometric-frame splitting. The sections come
from `GeometricFrames.evaluationIso`; the inverse evaluation map glues the
coproduct inclusions over the pulled-back coordinate cover. -/

variable {X S : Scheme.{u}} (Y : X.FiniteEtale) (n : ℕ)
  (v : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)

/-- A branch of the existing geometric-frame evaluation. -/
def nativeSection (i : ULift.{u} (Fin n)) : (GeometricFrames.frameOpen Y n).toScheme ⟶
    pullback Y.hom (GeometricFrames.frameMap Y n) :=
  Sigma.ι (fun _ : Fin n ↦ (GeometricFrames.frameOpen Y n).toScheme) i.down ≫
    (GeometricFrames.evaluationIso Y n).hom
@[simp] theorem nativeSection_eq (i : ULift.{u} (Fin n)) :
    nativeSection Y n i = GeometricFrames.coordinateSection Y n i.down := by
  simp [nativeSection, GeometricFrames.evaluationIso, GeometricFrames.evaluation]
def branchSection (i : ULift.{u} (Fin n)) : S ⟶ pullback Y.hom (v ≫ GeometricFrames.frameMap Y n) :=
  PullbackSections.branchSection Y (GeometricFrames.frameMap Y n) v
    (nativeSection Y n i) (by simp [GeometricFrames.coordinateSection])
def toFrame : pullback Y.hom (v ≫ GeometricFrames.frameMap Y n) ⟶
    pullback Y.hom (GeometricFrames.frameMap Y n) :=
  PullbackSections.toPullback Y _ v
theorem branchSection_isPullback (i : ULift.{u} (Fin n)) :
    IsPullback (branchSection Y n v i) v (toFrame Y n v) (nativeSection Y n i) :=
  PullbackSections.branchSection_isPullback _ _ _ _ _
instance branchSection_isOpenImmersion (i : ULift.{u} (Fin n)) : IsOpenImmersion (branchSection Y n v i) := by
  letI : IsOpenImmersion (nativeSection Y n i) := by rw [nativeSection_eq]; infer_instance
  rw [← (branchSection_isPullback Y n v i).isoPullback_hom_fst]
  infer_instance

def cover : (pullback Y.hom (v ≫ GeometricFrames.frameMap Y n)).OpenCover where
  I₀ := ULift.{u} (Fin n)
  X _ := S
  f := branchSection Y n v
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i ↦ inferInstance⟩
    intro p
    obtain ⟨i, t, ht⟩ := (GeometricFrames.coordinateCover Y n).exists_eq (toFrame Y n v p)
    obtain ⟨s, hs, _⟩ := Scheme.exists_preimage_of_isPullback
      (branchSection_isPullback Y n v ⟨i⟩) p t (by simpa [GeometricFrames.coordinateCover] using ht.symm)
    exact ⟨⟨i⟩, s, hs⟩

theorem sections_disjoint (i j : ULift.{u} (Fin n)) (hij : i ≠ j)
    {W : Scheme.{u}} (a b : W ⟶ S)
    (h : a ≫ branchSection Y n v i = b ≫ branchSection Y n v j) : IsEmpty W := by
  apply GeometricFrames.coordinateSections_disjoint Y n
    (fun he ↦ hij (ULift.ext _ _ he)) (a ≫ v) (b ≫ v)
  have ht := h =≫ toFrame Y n v
  simpa only [Category.assoc, (branchSection_isPullback Y n v i).w, (branchSection_isPullback Y n v j).w, nativeSection_eq] using ht

def evaluation : (∐ fun _ : ULift.{u} (Fin n) ↦ S) ⟶
    pullback Y.hom (v ≫ GeometricFrames.frameMap Y n) := Sigma.desc (branchSection Y n v)
theorem coproductInclusions_compatible (i j : ULift.{u} (Fin n)) :
    pullback.fst (branchSection Y n v i) (branchSection Y n v j) ≫ Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ S) i =
      pullback.snd (branchSection Y n v i) (branchSection Y n v j) ≫ Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ S) j := by
  by_cases hij : i = j
  · subst j
    rw [fst_eq_snd_of_mono_eq]
  · letI : IsEmpty (pullback (C := Scheme) (branchSection Y n v i) (branchSection Y n v j)) :=
      sections_disjoint Y n v i j hij (pullback.fst _ _) (pullback.snd _ _) pullback.condition
    exact isInitialOfIsEmpty.hom_ext _ _
/-- The inverse glues the specified coproduct inclusions. -/
def evaluationInverse : pullback Y.hom (v ≫ GeometricFrames.frameMap Y n) ⟶
    (∐ fun _ : ULift.{u} (Fin n) ↦ S) :=
  (cover Y n v).glueMorphisms (Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ S)) (coproductInclusions_compatible Y n v)
/-- The changed evaluation, with both inverse equations proved explicitly. -/
def evaluationIso : (∐ fun _ : ULift.{u} (Fin n) ↦ S) ≅
    pullback Y.hom (v ≫ GeometricFrames.frameMap Y n) where
  hom := evaluation Y n v
  inv := evaluationInverse Y n v
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    simp only [evaluation, Sigma.ι_desc_assoc, evaluationInverse,
      ← show (cover Y n v).f i = branchSection Y n v i from rfl,
      Scheme.Cover.ι_glueMorphisms, Category.comp_id]
  inv_hom_id := by
    apply (cover Y n v).hom_ext
    intro i
    change branchSection Y n v i ≫ evaluationInverse Y n v ≫ evaluation Y n v =
      branchSection Y n v i ≫ 𝟙 _
    simp only [evaluationInverse,
      ← show (cover Y n v).f i = branchSection Y n v i from rfl,
      Scheme.Cover.ι_glueMorphisms_assoc]
    simp [evaluation] <;> rfl

/-- Global sections of the coproduct are the product of the section rings. -/
def sigmaSectionsIso : Γ((∐ fun _ : ULift.{u} (Fin n) ↦ S), ⊤) ≅
    CommRingCat.of (ULift.{u} (Fin n) → Γ(S, ⊤)) :=
  Scheme.Γ.mapIso (opCoproductIsoProduct (fun _ : ULift.{u} (Fin n) ↦ S)) ≪≫
    PreservesProduct.iso Scheme.Γ (fun _ : ULift.{u} (Fin n) ↦ op S) ≪≫
      CommRingCat.piIsoPi _
/-- Canonical section coordinates induced by the changed evaluation. -/
def sectionsIso : Γ(pullback Y.hom (v ≫ GeometricFrames.frameMap Y n), ⊤) ≅
    CommRingCat.of (ULift.{u} (Fin n) → Γ(S, ⊤)) :=
  Scheme.Γ.mapIso (evaluationIso Y n v).op ≪≫ sigmaSectionsIso (S := S) n
end FrameSplitting
namespace FrameSplitting
variable {X S : Scheme.{u}} (Y : X.FiniteEtale) (n : ℕ)
  (v : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)
theorem sigmaSectionsIso_eval (i : ULift.{u} (Fin n)) :
    (sigmaSectionsIso (S := S) n).hom ≫ CommRingCat.ofHom (Pi.evalRingHom _ i) =
      (Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ S) i).appTop := by
  have hp : (CommRingCat.piIsoPi (fun _ : ULift.{u} (Fin n) ↦ Γ(S, ⊤))).hom ≫
      CommRingCat.ofHom (Pi.evalRingHom _ i) = Pi.π _ i := by
    exact limit.isoLimitCone_hom_π ⟨_, CommRingCat.piFanIsLimit _⟩ ⟨i⟩
  change Scheme.Γ.map (opCoproductIsoProduct (fun _ : ULift.{u} (Fin n) ↦ S)).hom ≫
    piComparison Scheme.Γ (fun _ : ULift.{u} (Fin n) ↦ op S) ≫
    (CommRingCat.piIsoPi (fun _ : ULift.{u} (Fin n) ↦ Γ(S, ⊤))).hom ≫
    CommRingCat.ofHom (Pi.evalRingHom _ i) = _
  rw [hp]
  erw [piComparison_comp_π]
  rw [← Scheme.Γ.map_comp, opCoproductIsoProduct_hom_comp_π]
  rfl
theorem sectionsIso_eval (i : ULift.{u} (Fin n)) :
    (sectionsIso Y n v).hom ≫ CommRingCat.ofHom (Pi.evalRingHom _ i) =
      (branchSection Y n v i).appTop := by
  simp only [sectionsIso, Iso.trans_hom]
  rw [Category.assoc, sigmaSectionsIso_eval]
  change (evaluation Y n v).appTop ≫ (Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ S) i).appTop = _
  rw [← Scheme.Hom.comp_appTop, evaluation, Sigma.ι_desc]
end FrameSplitting
namespace FrameSplitting
variable {X S : Scheme.{u}} (Y : X.FiniteEtale) (n : ℕ)
  (v : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)
def overSection (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g)
    (i : ULift.{u} (Fin n)) : S ⟶ pullback Y.hom g := by
  subst g
  exact branchSection Y n v i
def overEvaluationIso (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g) :
    (∐ fun _ : ULift.{u} (Fin n) ↦ S) ≅ pullback Y.hom g := by
  subst g
  exact evaluationIso Y n v
def overSectionsIso (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g) :
    Γ(pullback Y.hom g, ⊤) ≅ CommRingCat.of (ULift.{u} (Fin n) → Γ(S, ⊤)) := by
  subst g
  exact sectionsIso Y n v
def overCover (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g) :
    (pullback Y.hom g).OpenCover where
  I₀ := ULift.{u} (Fin n)
  X _ := S
  f := overSection Y n v g hv
  mem₀ := by
    subst g
    exact (cover Y n v).mem₀
@[simp] theorem overCover_f (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g)
    (i : ULift.{u} (Fin n)) : (overCover Y n v g hv).f i = overSection Y n v g hv i := rfl
instance overSection_isOpenImmersion (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g)
    (i : ULift.{u} (Fin n)) : IsOpenImmersion (overSection Y n v g hv i) := by
  subst g
  exact branchSection_isOpenImmersion _ _ _ _
@[reassoc (attr := simp)] theorem overSection_snd (g : S ⟶ X)
    (hv : v ≫ GeometricFrames.frameMap Y n = g) (i : ULift.{u} (Fin n)) :
    overSection Y n v g hv i ≫ pullback.snd Y.hom g = 𝟙 _ := by
  subst g
  simp [overSection, branchSection, PullbackSections.branchSection]
@[reassoc] theorem overSection_fst (g : S ⟶ X)
    (hv : v ≫ GeometricFrames.frameMap Y n = g) (i : ULift.{u} (Fin n)) :
    overSection Y n v g hv i ≫ pullback.fst Y.hom g =
      v ≫ (GeometricFrames.frameOpen Y n).ι ≫ (GeometricFrames.coordinate Y n i.down).left := by
  subst g
  simp [overSection, branchSection, PullbackSections.branchSection, GeometricFrames.coordinateSection,
    Category.assoc]
theorem overSectionsIso_eval (g : S ⟶ X)
    (hv : v ≫ GeometricFrames.frameMap Y n = g) (i : ULift.{u} (Fin n)) :
    (overSectionsIso Y n v g hv).hom ≫ CommRingCat.ofHom (Pi.evalRingHom _ i) =
      (overSection Y n v g hv i).appTop := by
  subst g
  exact sectionsIso_eval _ _ _ _
end FrameSplitting


namespace CommonSplitting

/-! Fiber products of the two frame charts form the common étale cover.
Every pair of branch functions indexes a specified open refinement. Affine
opens of these refinements are the flat affine base changes used below. -/

variable {X : Scheme.{u}} (Y Z : X.FiniteEtale)

/-- The actual fiber product of a frame chart for each object. -/
abbrev chart (n m : ℕ) := pullback (GeometricFrames.frameMap Y n) (GeometricFrames.frameMap Z m)
def chartMap (n m : ℕ) : chart Y Z n m ⟶ X :=
  pullback.fst _ _ ≫ GeometricFrames.frameMap Y n
instance chartMap_etale (n m : ℕ) : Etale (chartMap Y Z n m) := by
  dsimp [chartMap]
  infer_instance
/-- The two existing frame covering theorems give coverage by these fiber products. -/
theorem charts_cover : ∀ x : X, ∃ n m, ∃ p : chart Y Z n m, chartMap Y Z n m p = x := by
  intro x
  have hY := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp (GeometricFrames.charts_covering Y)
  have hZ := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp (GeometricFrames.charts_covering Z)
  obtain ⟨n, y, hy⟩ : ∃ n, ∃ y : (GeometricFrames.frameOpen Y n).toScheme,
      GeometricFrames.frameMap Y n y = x := by
    have hx : x ∈ ⋃ n, Set.range (GeometricFrames.chartToBase Y n).left := by rw [hY]; trivial
    obtain ⟨k, t, ht⟩ := Set.mem_iUnion.mp hx
    exact ⟨k, t, ht⟩
  obtain ⟨m, z, hz⟩ : ∃ m, ∃ z : (GeometricFrames.frameOpen Z m).toScheme,
      GeometricFrames.frameMap Z m z = x := by
    have hx : x ∈ ⋃ m, Set.range (GeometricFrames.chartToBase Z m).left := by rw [hZ]; trivial
    obtain ⟨k, t, ht⟩ := Set.mem_iUnion.mp hx
    exact ⟨k, t, ht⟩
  obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (GeometricFrames.frameMap Y n) (GeometricFrames.frameMap Z m))
    y z (hy.trans hz.symm)
  exact ⟨n, m, p, by simpa [chartMap, Scheme.Hom.comp_apply, hp] using hy⟩
def cover : Scheme.Cover (Scheme.precoverage @Etale) X where
  I₀ := ℕ × ℕ
  X nm := chart Y Z nm.1 nm.2
  f nm := chartMap Y Z nm.1 nm.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun nm ↦ inferInstance⟩
    intro x
    obtain ⟨n, m, p, hp⟩ := charts_cover Y Z x
    exact ⟨(n,m), p, hp⟩
end CommonSplitting


namespace FrameSplitting
variable {X S : Scheme.{u}} (Y : X.FiniteEtale) (n : ℕ)
  (v : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)
def coordinateEquiv (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g) :
    Γ(pullback Y.hom g, ⊤) ≃+* (ULift.{u} (Fin n) → Γ(S, ⊤)) :=
  (overSectionsIso Y n v g hv).commRingCatIsoToRingEquiv
theorem coordinateEquiv_apply (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g)
    (r : Γ(pullback Y.hom g, ⊤)) (i : ULift.{u} (Fin n)) :
    coordinateEquiv Y n v g hv r i = (overSection Y n v g hv i).appTop r :=
  ConcreteCategory.congr_hom (overSectionsIso_eval Y n v g hv i) r

/-- Pulling a frame branch back again agrees with composition of base maps. -/
@[reassoc]
theorem overSection_comp (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g)
    {S' : Scheme.{u}} (h : S' ⟶ S) (i : ULift.{u} (Fin n)) :
    overSection Y n (h ≫ v) (h ≫ g) (by rw [Category.assoc, hv]) i ≫
        PullbackSections.toPullback Y g h =
      h ≫ overSection Y n v g hv i := by
  apply pullback.hom_ext
  · simp only [PullbackSections.toPullback, Category.assoc, pullback.lift_fst,
      overSection_fst]
  · simp only [PullbackSections.toPullback, Category.assoc, pullback.lift_snd,
      overSection_snd_assoc, overSection_snd, Category.id_comp, Category.comp_id]

/-- Frame coordinates commute with restriction along any further base map. -/
theorem coordinateEquiv_baseChange (g : S ⟶ X)
    (hv : v ≫ GeometricFrames.frameMap Y n = g) {S' : Scheme.{u}} (h : S' ⟶ S)
    (r : Γ(pullback Y.hom g, ⊤)) (i : ULift.{u} (Fin n)) :
    coordinateEquiv Y n (h ≫ v) (h ≫ g) (by rw [Category.assoc, hv])
        ((PullbackSections.toPullback Y g h).appTop r) i =
      h.appTop (coordinateEquiv Y n v g hv r i) := by
  rw [coordinateEquiv_apply, coordinateEquiv_apply]
  have he := congrArg (fun f ↦ f.appTop) (overSection_comp Y n v g hv h i)
  simp only [Scheme.Hom.comp_appTop] at he
  exact ConcreteCategory.congr_hom he r
end FrameSplitting
namespace SplitEqualizer

/-! Transport the native literal equalizer by the canonical frame section
coordinates. The branch identities are proved on the actual refinements in
`CommonSplitting.affine_fixed_a` and `affine_fixed_b`. -/

variable {X S : Scheme.{u}} {Y Z : X.FiniteEtale} (a b : Z ⟶ Y) (g : S ⟶ X)
  (n m : ℕ) (vY : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)
  (vZ : S ⟶ (GeometricFrames.frameOpen Z m).toScheme)
  (hY : vY ≫ GeometricFrames.frameMap Y n = g)
  (hZ : vZ ≫ GeometricFrames.frameMap Z m = g)
  (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
  (hα : ∀ i, FrameSplitting.overSection Z m vZ g hZ i ≫ PullbackSections.pullbackHom g a =
    FrameSplitting.overSection Y n vY g hY (α i))
  (hβ : ∀ i, FrameSplitting.overSection Z m vZ g hZ i ≫ PullbackSections.pullbackHom g b =
    FrameSplitting.overSection Y n vY g hY (β i))
/-- The native literal equalizer on the actual scheme pullbacks. -/
abbrev algebra : Under Γ(S, ⊤) :=
  (CommRingCat.Under.equalizerFork (PullbackSections.map g a) (PullbackSections.map g b)).pt
include hα in
theorem coordinate_map (r : Γ(pullback Y.hom g, ⊤)) (i : ULift.{u} (Fin m)) :
    FrameSplitting.coordinateEquiv Z m vZ g hZ ((PullbackSections.map g a).right r) i =
      FrameSplitting.coordinateEquiv Y n vY g hY r (α i) := by
  rw [FrameSplitting.coordinateEquiv_apply, FrameSplitting.coordinateEquiv_apply]
  have h := congrArg (fun f ↦ f.appTop) (hα i)
  rw [Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h r

include hZ hα hβ in
theorem toFunctions_mem (r : (algebra a b g).right) :
    FrameSplitting.coordinateEquiv Y n vY g hY r.val ∈
      SplitFunctions.equalizerSubring (R := Γ(S, ⊤)) α β := by
  intro i
  have ha := coordinate_map a g n m vY vZ hY hZ α hα r.val i
  have hb := coordinate_map b g n m vY vZ hY hZ β hβ r.val i
  exact ha.symm.trans ((congrArg (fun z ↦ FrameSplitting.coordinateEquiv Z m vZ g hZ z i)
    r.property).trans hb)

include hZ hα hβ in
theorem fromFunctions_mem (r : SplitFunctions.equalizerSubring (R := Γ(S, ⊤)) α β) :
    (PullbackSections.map g a).right ((FrameSplitting.coordinateEquiv Y n vY g hY).symm r.val) =
      (PullbackSections.map g b).right ((FrameSplitting.coordinateEquiv Y n vY g hY).symm r.val) := by
  apply (FrameSplitting.coordinateEquiv Z m vZ g hZ).injective
  funext i
  rw [coordinate_map a g n m vY vZ hY hZ α hα,
    coordinate_map b g n m vY vZ hY hZ β hβ]
  simpa only [RingEquiv.apply_symm_apply] using r.property i

/-- Coordinates and inverse coordinates on the literal equalizer subring. -/
def equalizerEquiv : (algebra a b g).right ≃+* SplitFunctions.equalizerSubring (R := Γ(S, ⊤)) α β where
  toFun r := ⟨FrameSplitting.coordinateEquiv Y n vY g hY r.val,
    toFunctions_mem a b g n m vY vZ hY hZ α β hα hβ r⟩
  invFun r := ⟨(FrameSplitting.coordinateEquiv Y n vY g hY).symm r.val,
    fromFunctions_mem a b g n m vY vZ hY hZ α β hα hβ r⟩
  left_inv r := by
    apply Subtype.ext
    exact (FrameSplitting.coordinateEquiv Y n vY g hY).symm_apply_apply r.val
  right_inv r := by
    apply Subtype.ext
    exact (FrameSplitting.coordinateEquiv Y n vY g hY).apply_symm_apply r.val
  map_mul' r s := by
    apply Subtype.ext
    exact map_mul (FrameSplitting.coordinateEquiv Y n vY g hY) r.val s.val
  map_add' r s := by
    apply Subtype.ext
    exact map_add (FrameSplitting.coordinateEquiv Y n vY g hY) r.val s.val
end SplitEqualizer
namespace SplitEqualizer
variable {X S : Scheme.{u}} {Y Z : X.FiniteEtale} (a b : Z ⟶ Y) (g : S ⟶ X)
  (n m : ℕ) (vY : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)
  (vZ : S ⟶ (GeometricFrames.frameOpen Z m).toScheme)
  (hY : vY ≫ GeometricFrames.frameMap Y n = g)
  (hZ : vZ ≫ GeometricFrames.frameMap Z m = g)
  (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
  (hα : ∀ i, FrameSplitting.overSection Z m vZ g hZ i ≫ PullbackSections.pullbackHom g a =
    FrameSplitting.overSection Y n vY g hY (α i))
  (hβ : ∀ i, FrameSplitting.overSection Z m vZ g hZ i ≫ PullbackSections.pullbackHom g b =
    FrameSplitting.overSection Y n vY g hY (β i))
/-- The literal equalizer is the function algebra of the generated branch quotient. -/
def functionAlgebraIso : (algebra a b g).right ≅ SplitFunctions.coequalizerFunctionRing (R := Γ(S, ⊤)) α β :=
  (equalizerEquiv a b g n m vY vZ hY hZ α β hα hβ).toCommRingCatIso ≪≫
    SplitFunctions.equalizerCoequalizerIso α β

theorem functionAlgebraIso_hom_apply (r : (algebra a b g).right) (j : ULift.{u} (Fin n)) :
    (functionAlgebraIso a b g n m vY vZ hY hZ α β hα hβ).hom r (SplitFunctions.quotientMk α β j) =
      (FrameSplitting.overSection Y n vY g hY j).appTop r.val := by
  change FrameSplitting.coordinateEquiv Y n vY g hY r.val j = _
  exact FrameSplitting.coordinateEquiv_apply _ _ _ _ _ _ _
theorem functionAlgebraIso_inv_inclusion (f : SplitFunctions.quotientIndex α β → Γ(S, ⊤)) :
    ((functionAlgebraIso a b g n m vY vZ hY hZ α β hα hβ).inv f).val =
      (FrameSplitting.coordinateEquiv Y n vY g hY).symm
        (fun j ↦ f (SplitFunctions.quotientMk α β j)) := rfl

/-- A base scalar becomes the constant function on the quotient indices. -/
theorem functionAlgebraIso_base (r : Γ(S, ⊤)) (q : SplitFunctions.quotientIndex α β) :
    (functionAlgebraIso a b g n m vY vZ hY hZ α β hα hβ).hom
      ((algebra a b g).hom r) q = r := by
  refine Quotient.inductionOn' q (fun j ↦ ?_)
  change FrameSplitting.coordinateEquiv Y n vY g hY ((pullback.snd Y.hom g).appTop r) j = r
  rw [FrameSplitting.coordinateEquiv_apply]
  change ((pullback.snd Y.hom g).appTop ≫
    (FrameSplitting.overSection Y n vY g hY j).appTop) r = r
  rw [← Scheme.Hom.comp_appTop, FrameSplitting.overSection_snd]
  rfl

/-- The local model respects the specified base algebra structure. -/
def functionAlgebraUnderIso : algebra a b g ≅
    Under.mk (CommRingCat.ofHom (RingHom.pi
      (fun _ : SplitFunctions.quotientIndex α β ↦ RingHom.id Γ(S, ⊤)))) :=
  Under.isoMk (functionAlgebraIso a b g n m vY vZ hY hZ α β hα hβ) (by
    ext r
    funext q
    exact functionAlgebraIso_base a b g n m vY vZ hY hZ α β hα hβ r q)
end SplitEqualizer


namespace CommonSplitting
variable {X : Scheme.{u}} {Y Z : X.FiniteEtale} (a b : Z ⟶ Y) (n m : ℕ)
abbrev ySection (i : ULift.{u} (Fin n)) : chart Y Z n m ⟶ pullback Y.hom (chartMap Y Z n m) :=
  FrameSplitting.overSection Y n (pullback.fst _ _) _ rfl i
abbrev zSection (i : ULift.{u} (Fin m)) : chart Y Z n m ⟶ pullback Z.hom (chartMap Y Z n m) :=
  FrameSplitting.overSection Z m (pullback.snd _ _) _ pullback.condition.symm i

/-- The locus where a source branch maps into a specified target branch. -/
def branchOpen (f : Z ⟶ Y) (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
    (chart Y Z n m).Opens :=
  (zSection (Y := Y) (Z := Z) n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) f) ⁻¹ᵁ
    (ySection (Y := Y) (Z := Z) n m j).opensRange

/-- The finite intersection fixing every branch of both arrows. -/
def refinement (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n)) : (chart Y Z n m).Opens :=
  ⨅ i, branchOpen n m a i (α i) ⊓ branchOpen n m b i (β i)

theorem refinement_mem (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n)) (p : chart Y Z n m) :
    p ∈ refinement a b n m α β ↔
      ∀ i, (zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) a) p ∈
        (ySection n m (α i)).opensRange ∧
        (zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) b) p ∈
        (ySection n m (β i)).opensRange := by
  simp only [refinement, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf,
    Set.mem_iInter, TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
  rfl

/-- All pairs of branch functions give an explicitly indexed open cover. -/
def refinementCover : (chart Y Z n m).OpenCover where
  I₀ := (ULift.{u} (Fin m) → ULift.{u} (Fin n)) × (ULift.{u} (Fin m) → ULift.{u} (Fin n))
  X ab := (refinement a b n m ab.1 ab.2).toScheme
  f ab := (refinement a b n m ab.1 ab.2).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun ab ↦ inferInstance⟩
    intro p
    have ha : ∀ i : ULift.{u} (Fin m), ∃ j : ULift.{u} (Fin n),
        (zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) a) p ∈
          (ySection n m j).opensRange := by
      intro i
      obtain ⟨j, t, ht⟩ := (FrameSplitting.overCover Y n (pullback.fst _ _) _ rfl).exists_eq
        ((zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) a) p)
      exact ⟨j, t, ht⟩
    have hb : ∀ i : ULift.{u} (Fin m), ∃ j : ULift.{u} (Fin n),
        (zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) b) p ∈
          (ySection n m j).opensRange := by
      intro i
      obtain ⟨j, t, ht⟩ := (FrameSplitting.overCover Y n (pullback.fst _ _) _ rfl).exists_eq
        ((zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) b) p)
      exact ⟨j, t, ht⟩
    obtain ⟨α, hα⟩ := Classical.axiomOfChoice ha
    obtain ⟨β, hβ⟩ := Classical.axiomOfChoice hb
    exact ⟨(α,β), ⟨p, (refinement_mem a b n m α β p).mpr (fun i ↦ ⟨hα i,hβ i⟩)⟩, rfl⟩

/-- On its branch locus the map equals the specified target section. -/
theorem fixedBranch (f : Z ⟶ Y) (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n))
    (U : (chart Y Z n m).Opens) (hU : U ≤ branchOpen n m f i j) :
    U.ι ≫ zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) f =
      U.ι ≫ ySection n m j := by
  let s := ySection (Y := Y) (Z := Z) n m j
  let t := U.ι ≫ zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) f
  have hrange : Set.range t ⊆ Set.range s := by
    rintro _ ⟨p,rfl⟩
    exact hU p.property
  let l := IsOpenImmersion.lift s t hrange
  have hl : l ≫ s = t := IsOpenImmersion.lift_fac s t hrange
  have hl' : l = U.ι := by
    have h := hl =≫ pullback.snd Y.hom (chartMap Y Z n m)
    simpa [s,t,Category.assoc, PullbackSections.pullbackHom_snd] using h
  exact hl.symm.trans (congrArg (fun k ↦ k ≫ s) hl')

variable (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
theorem fixed_a (i : ULift.{u} (Fin m)) :
    (refinement a b n m α β).ι ≫ zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) a =
      (refinement a b n m α β).ι ≫ ySection n m (α i) :=
  fixedBranch n m a i (α i) _ ((iInf_le _ i).trans inf_le_left)
theorem fixed_b (i : ULift.{u} (Fin m)) :
    (refinement a b n m α β).ι ≫ zSection n m i ≫ PullbackSections.pullbackHom (chartMap Y Z n m) b =
      (refinement a b n m α β).ι ≫ ySection n m (β i) :=
  fixedBranch n m b i (β i) _ ((iInf_le _ i).trans inf_le_right)
end CommonSplitting



namespace CommonSplitting
variable {X : Scheme.{u}} {Y Z : X.FiniteEtale} (a b : Z ⟶ Y) (n m : ℕ)
  (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
  (V : (refinement a b n m α β).toScheme.affineOpens)
abbrev affineChart : Scheme.{u} := (V : (refinement a b n m α β).toScheme.Opens).toScheme
def affineToCommon : affineChart a b n m α β V ⟶ chart Y Z n m :=
  (V : (refinement a b n m α β).toScheme.Opens).ι ≫ (refinement a b n m α β).ι
def affineToBase : affineChart a b n m α β V ⟶ X :=
  affineToCommon a b n m α β V ≫ chartMap Y Z n m
instance affineToBase_etale : Etale (affineToBase a b n m α β V) := by
  dsimp [affineToBase, affineToCommon]
  infer_instance
instance affineChart_isAffine : IsAffine (affineChart a b n m α β V) := V.property

def affineYFrame : affineChart a b n m α β V ⟶ (GeometricFrames.frameOpen Y n).toScheme :=
  affineToCommon a b n m α β V ≫ pullback.fst _ _
def affineZFrame : affineChart a b n m α β V ⟶ (GeometricFrames.frameOpen Z m).toScheme :=
  affineToCommon a b n m α β V ≫ pullback.snd _ _
theorem affineYFrame_fac : affineYFrame a b n m α β V ≫ GeometricFrames.frameMap Y n =
    affineToBase a b n m α β V := by rfl
theorem affineZFrame_fac : affineZFrame a b n m α β V ≫ GeometricFrames.frameMap Z m =
    affineToBase a b n m α β V := by
  simp only [affineZFrame, affineToBase, chartMap, Category.assoc, pullback.condition]

abbrev affineYSection (j : ULift.{u} (Fin n)) :=
  FrameSplitting.overSection Y n (affineYFrame a b n m α β V) (affineToBase a b n m α β V)
    (affineYFrame_fac a b n m α β V) j
abbrev affineZSection (i : ULift.{u} (Fin m)) :=
  FrameSplitting.overSection Z m (affineZFrame a b n m α β V) (affineToBase a b n m α β V)
    (affineZFrame_fac a b n m α β V) i

theorem affine_fixed_a (i : ULift.{u} (Fin m)) :
    affineZSection a b n m α β V i ≫ PullbackSections.pullbackHom (affineToBase a b n m α β V) a =
      affineYSection a b n m α β V (α i) := by
  apply pullback.hom_ext
  · have h := congrArg (fun f ↦ (V : (refinement a b n m α β).toScheme.Opens).ι ≫
        f ≫ pullback.fst Y.hom (chartMap Y Z n m)) (fixed_a a b n m α β i)
    simpa only [affineYSection, affineZSection, Category.assoc,
      PullbackSections.pullbackHom_fst, PullbackSections.pullbackHom_fst_assoc, FrameSplitting.overSection_fst,
      FrameSplitting.overSection_fst_assoc, affineYFrame, affineZFrame, affineToCommon] using h
  · simp only [Category.assoc, PullbackSections.pullbackHom_snd, FrameSplitting.overSection_snd]

theorem affine_fixed_b (i : ULift.{u} (Fin m)) :
    affineZSection a b n m α β V i ≫ PullbackSections.pullbackHom (affineToBase a b n m α β V) b =
      affineYSection a b n m α β V (β i) := by
  apply pullback.hom_ext
  · have h := congrArg (fun f ↦ (V : (refinement a b n m α β).toScheme.Opens).ι ≫
        f ≫ pullback.fst Y.hom (chartMap Y Z n m)) (fixed_b a b n m α β i)
    simpa only [affineYSection, affineZSection, Category.assoc,
      PullbackSections.pullbackHom_fst, PullbackSections.pullbackHom_fst_assoc, FrameSplitting.overSection_fst,
      FrameSplitting.overSection_fst_assoc, affineYFrame, affineZFrame, affineToCommon] using h
  · simp only [Category.assoc, PullbackSections.pullbackHom_snd, FrameSplitting.overSection_snd]
end CommonSplitting
namespace CommonSplitting
variable {X : Scheme.{u}} {Y Z : X.FiniteEtale} (a b : Z ⟶ Y)
/-- The covering family of all affine opens in all branch refinements. -/
def affineCover : Scheme.Cover (Scheme.precoverage @Etale) X where
  I₀ := Σ nm : ℕ × ℕ,
    Σ ab : (ULift.{u} (Fin nm.2) → ULift.{u} (Fin nm.1)) ×
      (ULift.{u} (Fin nm.2) → ULift.{u} (Fin nm.1)),
      (refinement a b nm.1 nm.2 ab.1 ab.2).toScheme.affineOpens
  X ix := affineChart a b ix.1.1 ix.1.2 ix.2.1.1 ix.2.1.2 ix.2.2
  f ix := affineToBase a b ix.1.1 ix.1.2 ix.2.1.1 ix.2.1.2 ix.2.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun ix ↦ inferInstance⟩
    intro x
    obtain ⟨n,m,p,hp⟩ := charts_cover Y Z x
    obtain ⟨ab,q,hq⟩ := (refinementCover a b n m).exists_eq p
    obtain ⟨V,r,hr⟩ := (refinement a b n m ab.1 ab.2).toScheme.directedAffineCover.exists_eq q
    change (refinement a b n m ab.1 ab.2).toScheme.affineOpens at V
    refine ⟨⟨(n,m),ab,V⟩,r,?_⟩
    change (chartMap Y Z n m) ((refinement a b n m ab.1 ab.2).ι
      ((V : (refinement a b n m ab.1 ab.2).toScheme.Opens).ι r)) = x
    change (refinement a b n m ab.1 ab.2).ι q = p at hq
    change (V : (refinement a b n m ab.1 ab.2).toScheme.Opens).ι r = q at hr
    rw [hr,hq,hp]

variable (n m : ℕ) (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
  (V : (refinement a b n m α β).toScheme.affineOpens)
/-- The literal equalizer on an actual affine pullback is the quotient function algebra. -/
def localModelIso :
    (SplitEqualizer.algebra a b (affineToBase a b n m α β V)).right ≅
      SplitFunctions.coequalizerFunctionRing (R := Γ(affineChart a b n m α β V, ⊤)) α β :=
  (SplitEqualizer.equalizerEquiv a b (affineToBase a b n m α β V) n m
    (affineYFrame a b n m α β V) (affineZFrame a b n m α β V)
    (affineYFrame_fac a b n m α β V) (affineZFrame_fac a b n m α β V)
    α β (affine_fixed_a a b n m α β V) (affine_fixed_b a b n m α β V)).toCommRingCatIso ≪≫
      SplitFunctions.equalizerCoequalizerIso α β

/-- The local function-algebra comparison retains the specified base scalars. -/
def localModelUnderIso :
    SplitEqualizer.algebra a b (affineToBase a b n m α β V) ≅
      Under.mk (CommRingCat.ofHom (RingHom.pi
        (fun _ : SplitFunctions.quotientIndex α β ↦
          RingHom.id Γ(affineChart a b n m α β V, ⊤)))) :=
  SplitEqualizer.functionAlgebraUnderIso a b (affineToBase a b n m α β V) n m
    (affineYFrame a b n m α β V) (affineZFrame a b n m α β V)
    (affineYFrame_fac a b n m α β V) (affineZFrame_fac a b n m α β V)
    α β (affine_fixed_a a b n m α β V) (affine_fixed_b a b n m α β V)

/-- Flat affine base change and the split comparison, as an isomorphism of base algebras. -/
def baseChangedLocalModelUnderIso [IsAffine X] :
    (Under.pushout (affineToBase a b n m α β V).appTop).obj
      (CommRingCat.Under.equalizerFork
        (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt ≅
      Under.mk (CommRingCat.ofHom (RingHom.pi
        (fun _ : SplitFunctions.quotientIndex α β ↦
          RingHom.id Γ(affineChart a b n m α β V, ⊤)))) :=
  PullbackSections.algebraBaseChangeIso (affineToBase a b n m α β V) a b ≪≫
    localModelUnderIso a b n m α β V

/-- Flat affine base change followed by the explicit split-function computation. -/
def baseChangedLocalModelIso [IsAffine X] :
    pushout (CommRingCat.Under.equalizerFork (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt.hom
      (affineToBase a b n m α β V).appTop ≅
      SplitFunctions.coequalizerFunctionRing (R := Γ(affineChart a b n m α β V, ⊤)) α β :=
  (Under.forget _).mapIso (PullbackSections.algebraBaseChangeIso (affineToBase a b n m α β V) a b) ≪≫
    localModelIso a b n m α β V

/-- Pulling an original equalizer section to a split affine chart evaluates
its original inclusion on the specified frame branch. -/
theorem baseChangedLocalModelIso_inl_apply [IsAffine X]
    (r : (CommRingCat.Under.equalizerFork
      (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt.right)
    (j : ULift.{u} (Fin n)) :
    (baseChangedLocalModelIso a b n m α β V).hom
        ((pushout.inl (CommRingCat.Under.equalizerFork
          (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt.hom
            (affineToBase a b n m α β V).appTop).hom r) (SplitFunctions.quotientMk α β j) =
      (affineYSection a b n m α β V j ≫
        pullback.fst Y.hom (affineToBase a b n m α β V)).appTop
          ((CommRingCat.Under.equalizerFork
            (PullbackSections.originalMap a) (PullbackSections.originalMap b)).ι.right r) := by
  let g := affineToBase a b n m α β V
  let e := PullbackSections.algebraBaseChangeIso g a b
  let f := e.hom.right ((pushout.inl (CommRingCat.Under.equalizerFork
    (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt.hom g.appTop).hom r)
  have hf : f.val = (pullback.fst Y.hom g).appTop
      ((CommRingCat.Under.equalizerFork
        (PullbackSections.originalMap a) (PullbackSections.originalMap b)).ι.right r) :=
    ConcreteCategory.congr_hom (PullbackSections.algebraBaseChangeIso_inl_inclusion g a b) r
  change FrameSplitting.coordinateEquiv Y n (affineYFrame a b n m α β V) g
    (affineYFrame_fac a b n m α β V) f.val j = _
  rw [FrameSplitting.coordinateEquiv_apply, hf, Scheme.Hom.comp_appTop]
  rfl
end CommonSplitting


namespace Coequalizer

variable {Z Y : FiniteEtale X} (a b : Z ⟶ Y)

/-- The inverse-image open of a finite étale scheme above a base open. -/
abbrev preimage (W : FiniteEtale X) (U : X.Opens) : W.left.Opens :=
  W.hom ⁻¹ᵁ U

/-- Sections of the affine base open, in the native affine-scheme convention. -/
abbrev baseRing (U : X.Opens) : CommRingCat.{u} :=
  Γ((U : X.Opens).toScheme, ⊤)

/-- Sections above a base open, retaining the native affine scheme. -/
abbrev sectionRing (W : FiniteEtale X) (U : X.Opens) : CommRingCat.{u} :=
  Γ((preimage W U).toScheme, ⊤)

/-- An affine-open label supplies its given native affine inverse. -/
instance baseIsAffine (U : X.affineOpens) : IsAffine (U : X.Opens).toScheme := U.property

/-- The affine structural map to a base open. -/
abbrev structureMap (W : FiniteEtale X) (U : X.Opens) :
    (preimage W U).toScheme ⟶ (U : X.Opens).toScheme :=
  W.hom ∣_ U

/-- The section algebra above a base open. -/
def sectionAlgebra (W : FiniteEtale X) (U : X.Opens) : Under (baseRing U) :=
  Under.mk (structureMap W U).appTop

/-- Restrict a morphism over the base to its actual inverse-image opens. -/
def restrictHom {W W' : FiniteEtale X} (f : W ⟶ W') (U : X.Opens) :
    (preimage W U).toScheme ⟶ (preimage W' U).toScheme :=
  f.left.resLE (preimage W' U) (preimage W U) (by
    change W.hom ⁻¹ᵁ U ≤ (f.left ≫ W'.hom) ⁻¹ᵁ U
    rw [MorphismProperty.Over.w f])

/-- The induced section-algebra map; its underlying map is the actual restriction. -/
def sectionMap {W W' : FiniteEtale X} (f : W ⟶ W') (U : X.Opens) :
    sectionAlgebra W' U ⟶ sectionAlgebra W U :=
  Under.homMk (restrictHom f U).appTop (by
    change (structureMap W' U).appTop ≫ (restrictHom f U).appTop =
      (structureMap W U).appTop
    rw [← Scheme.Hom.comp_appTop]
    congr 1
    apply (cancel_mono U.ι).1
    simp [restrictHom, structureMap, Category.assoc, morphismRestrict_ι,
      Scheme.Hom.resLE_comp_ι_assoc, MorphismProperty.Over.w])

/-- Restricting a composite over the base composes the restricted morphisms. -/
theorem restrictHom_comp {W W' W'' : FiniteEtale X} (f : W ⟶ W') (g : W' ⟶ W'')
    (U : X.Opens) : restrictHom (f ≫ g) U = restrictHom f U ≫ restrictHom g U := by
  dsimp [restrictHom]
  rw [Scheme.Hom.resLE_comp_resLE]

/-- The section maps are contravariantly compatible with composition. -/
theorem sectionMap_comp {W W' W'' : FiniteEtale X} (f : W ⟶ W') (g : W' ⟶ W'')
    (U : X.Opens) : sectionMap (f ≫ g) U = sectionMap g U ≫ sectionMap f U := by
  ext : 1
  change (restrictHom (f ≫ g) U).appTop =
    (restrictHom g U).appTop ≫ (restrictHom f U).appTop
  rw [restrictHom_comp, Scheme.Hom.comp_appTop]

/-- The literal equalizer algebra, with inherited ring operations and inclusion. -/
def algebra (U : X.Opens) : Under (baseRing U) :=
  (CommRingCat.Under.equalizerFork (sectionMap a U) (sectionMap b U)).pt

/-- The literal subring equalizer used for the quotient chart. -/
abbrev ring (U : X.Opens) : CommRingCat.{u} :=
  (algebra a b U).right

/-- Inclusion of the equalizer subring in the sections of `Y`. -/
def inclusion (U : X.Opens) : ring a b U ⟶ sectionRing Y U :=
  (CommRingCat.Under.equalizerFork (sectionMap a U) (sectionMap b U)).ι.right

/-- The native equalizer lift is restriction of a ring map to its equalizing values. -/
def algebraIsLimit (U : X.Opens) :
    IsLimit (CommRingCat.Under.equalizerFork (sectionMap a U) (sectionMap b U)) :=
  CommRingCat.Under.equalizerForkIsLimit _ _

section SplitModels

variable {X : Scheme.{u}}
/-- The actual finite étale object restricted to a base open. -/
def restrictedObject (W : X.FiniteEtale) (U : X.Opens) : U.toScheme.FiniteEtale := by
  letI : IsFinite W.hom := W.prop.1
  letI : Etale W.hom := W.prop.2
  exact MorphismProperty.Over.mk _ (structureMap W U)
    ⟨inferInstanceAs (IsFinite (W.hom ∣_ U)), inferInstanceAs (Etale (W.hom ∣_ U))⟩
def restrictedHom {W W' : X.FiniteEtale} (f : W ⟶ W') (U : X.Opens) :
    restrictedObject W U ⟶ restrictedObject W' U :=
  MorphismProperty.Over.homMk (restrictHom f U) (by
    change restrictHom f U ≫ structureMap W' U = structureMap W U
    apply (cancel_mono U.ι).1
    simp [restrictHom, structureMap, Category.assoc, morphismRestrict_ι,
      Scheme.Hom.resLE_comp_ι_assoc])
variable {Y Z : X.FiniteEtale} (a b : Z ⟶ Y)
/-- Compare the original chart algebra after any flat affine base change. -/
def flatAffineAlgebraBaseChangeIso {S : Scheme.{u}} [IsAffine S]
    (U : X.affineOpens) (g : S ⟶ (U : X.Opens).toScheme) [Flat g] :
    (Under.pushout g.appTop).obj (algebra a b U) ≅
      (CommRingCat.Under.equalizerFork (PullbackSections.map g (restrictedHom a U))
        (PullbackSections.map g (restrictedHom b U))).pt := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  exact PullbackSections.algebraBaseChangeIso g (restrictedHom a U) (restrictedHom b U)
/-- The actual affine étale splitting cover of an original base chart. -/
def splitCover (U : X.affineOpens) :
    Scheme.Cover (Scheme.precoverage @Etale) (U : X.Opens).toScheme :=
  CommonSplitting.affineCover (restrictedHom a U) (restrictedHom b U)
/-- The original literal chart equalizer on each splitting chart is the quotient function algebra. -/
def splitChartRingIso (U : X.affineOpens) (n m : ℕ)
    (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
    (V : (CommonSplitting.refinement (restrictedHom a U) (restrictedHom b U) n m α β).toScheme.affineOpens) :
    pushout (algebra a b U).hom
      (CommonSplitting.affineToBase (restrictedHom a U) (restrictedHom b U) n m α β V).appTop ≅
      SplitFunctions.coequalizerFunctionRing
        (R := Γ(CommonSplitting.affineChart (restrictedHom a U) (restrictedHom b U) n m α β V, ⊤)) α β := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  exact CommonSplitting.baseChangedLocalModelIso (restrictedHom a U) (restrictedHom b U) n m α β V

/-- The split model computes the original literal equalizer inclusion. -/
theorem splitChartRingIso_inl_apply (U : X.affineOpens) (n m : ℕ)
    (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
    (V : (CommonSplitting.refinement (restrictedHom a U) (restrictedHom b U) n m α β).toScheme.affineOpens)
    (r : ring a b U) (j : ULift.{u} (Fin n)) :
    (splitChartRingIso a b U n m α β V).hom
        ((pushout.inl (algebra a b U).hom
          (CommonSplitting.affineToBase (restrictedHom a U) (restrictedHom b U) n m α β V).appTop).hom r)
        (SplitFunctions.quotientMk α β j) =
      (CommonSplitting.affineYSection (restrictedHom a U) (restrictedHom b U) n m α β V j ≫
        pullback.fst (restrictedObject Y U).hom
          (CommonSplitting.affineToBase (restrictedHom a U) (restrictedHom b U) n m α β V)).appTop
        (inclusion a b U r) := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  exact CommonSplitting.baseChangedLocalModelIso_inl_apply
    (restrictedHom a U) (restrictedHom b U) n m α β V r j

end SplitModels

/-- Restriction between the affine base section rings. -/
def baseRestrict {U V : X.Opens} (h : U ≤ V) : baseRing V ⟶ baseRing U :=
  (X.homOfLE h).appTop

/-- Restriction between the corresponding section rings above the base. -/
def sectionRestrict (W : FiniteEtale X) {U V : X.Opens} (h : U ≤ V) :
    sectionRing W V ⟶ sectionRing W U :=
  (W.left.homOfLE (W.hom.preimage_mono h)).appTop

/-- Section maps commute with restriction to a smaller base open. -/
theorem sectionMap_restrict {W W' : FiniteEtale X} (f : W ⟶ W')
    {U V : X.Opens} (h : U ≤ V) :
    (sectionMap f V).right ≫ sectionRestrict W h =
      sectionRestrict W' h ≫ (sectionMap f U).right := by
  change (restrictHom f V).appTop ≫
      (W.left.homOfLE (W.hom.preimage_mono h)).appTop =
    (W'.left.homOfLE (W'.hom.preimage_mono h)).appTop ≫ (restrictHom f U).appTop
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  congr 1
  apply (cancel_mono (preimage W' V).ι).1
  simp [restrictHom, Category.assoc]

/-- Restriction on equalizers is literally restriction on the underlying section. -/
def restrict {U V : X.Opens} (h : U ≤ V) : ring a b V ⟶ ring a b U :=
  CommRingCat.ofHom
    { toFun := fun s ↦ ⟨sectionRestrict Y h s.val, by
        have ha := congrArg (fun f ↦ f s.val) (sectionMap_restrict a h)
        have hb := congrArg (fun f ↦ f s.val) (sectionMap_restrict b h)
        exact ha.symm.trans ((congrArg (sectionRestrict Z h) s.property).trans hb)⟩
      map_one' := by apply Subtype.ext; exact map_one _
      map_mul' := by intro x y; apply Subtype.ext; exact map_mul _ _ _
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := by intro x y; apply Subtype.ext; exact map_add _ _ _ }

/-- Equalizer restriction is the identity on an unchanged open. -/
theorem restrict_id (U : X.Opens) : restrict a b (le_refl U) = 𝟙 (ring a b U) := by
  ext s
  apply Subtype.ext
  change (Y.left.homOfLE _).appTop s.val = s.val
  rw [show Y.left.homOfLE (Y.hom.preimage_mono (le_refl U)) = 𝟙 _ from
    Y.left.homOfLE_rfl (preimage Y U)]
  rfl

/-- Equalizer restrictions compose on their underlying sections. -/
theorem restrict_comp {U V W : X.Opens} (h : U ≤ V) (k : V ≤ W) :
    restrict a b (h.trans k) = restrict a b k ≫ restrict a b h := by
  ext s
  apply Subtype.ext
  change (Y.left.homOfLE _).appTop s.val =
    ((Y.left.homOfLE (Y.hom.preimage_mono k)).appTop ≫
      (Y.left.homOfLE (Y.hom.preimage_mono h)).appTop) s.val
  rw [← Scheme.Hom.comp_appTop, Scheme.homOfLE_homOfLE]

/-- Affineness above an affine base open comes from the supplied finite morphism. -/
instance preimageIsAffine (W : FiniteEtale X) (U : X.affineOpens) :
    IsAffine (preimage W U).toScheme :=
  @IsAffineHom.isAffine_preimage W.left X W.hom
    (W.prop.1 : IsFinite W.hom).toIsAffineHom (U : X.Opens) U.property

/-- The original finite morphism supplies the actual affine section pushout square. -/
theorem sectionPushout (W : FiniteEtale X) {U V : X.affineOpens} (h : U ≤ V) :
    IsPushout (sectionAlgebra W V).hom (baseRestrict h)
      (sectionRestrict W h) (sectionAlgebra W U).hom := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  letI : IsAffine (V : X.Opens).toScheme := V.property
  letI : IsAffineHom W.hom := (W.prop.1 : IsFinite W.hom).toIsAffineHom
  letI : IsAffine (W.hom ⁻¹ᵁ (U : X.Opens)).toScheme := preimageIsAffine W U
  letI : IsAffine (W.hom ⁻¹ᵁ (V : X.Opens)).toScheme := preimageIsAffine W V
  let square : IsPullback (structureMap W U)
      (W.left.homOfLE (W.hom.preimage_mono h))
      (X.homOfLE h) (structureMap W V) :=
    IsOpenImmersion.isPullback _ _ _ _
      (morphismRestrict_homOfLE W.hom (U : X.Opens) (V : X.Opens) h).symm
      (by
        rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE,
          ← Scheme.Hom.comp_preimage]
        change (W.hom ∣_ (V : X.Opens) ≫ (V : X.Opens).ι) ⁻¹ᵁ (U : X.Opens) = _
        rw [morphismRestrict_ι, Scheme.Hom.comp_preimage])
  exact (@isPushout_appTop_of_isPullback
    (U : X.Opens).toScheme (preimage W V).toScheme (V : X.Opens).toScheme
    (preimage W U).toScheme (structureMap W U)
    (W.left.homOfLE (W.hom.preimage_mono h)) (X.homOfLE h) (structureMap W V)
    U.property (preimageIsAffine W V) V.property square).flip

/-- The section base-change isomorphism comes from the two actual pushout desc maps. -/
def sectionBaseChangeIso (W : FiniteEtale X) {U V : X.affineOpens} (h : U ≤ V) :
    (Under.pushout (baseRestrict h)).obj (sectionAlgebra W V) ≅ sectionAlgebra W U :=
  Under.isoMk (sectionPushout W h).isoPushout.symm
    ((sectionPushout W h).inr_isoPushout_inv)

/-- Flat base change preserves the equalizer with its native universal lift. -/
def baseChangedAlgebraIsLimit {U V : X.affineOpens} (h : U ≤ V) :
    IsLimit ((Under.pushout (baseRestrict h)).mapCone
      (CommRingCat.Under.equalizerFork (sectionMap a V) (sectionMap b V))) := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  letI : IsAffine (V : X.Opens).toScheme := V.property
  letI : PreservesFiniteLimits (Under.pushout (baseRestrict h)) :=
    CommRingCat.Under.preservesFiniteLimits_of_flat _ (X.homOfLE h).flat_appTop
  exact SplitFunctions.preservedEqualizerIsLimit _ (sectionMap a V) (sectionMap b V)

/-- Base change of the actual section maps commutes with the chart identifications. -/
theorem sectionBaseChangeIso_naturality {W W' : FiniteEtale X} (f : W ⟶ W')
    {U V : X.affineOpens} (h : U ≤ V) :
    (Under.pushout (baseRestrict h)).map (sectionMap f V) ≫
        (sectionBaseChangeIso W h).hom =
      (sectionBaseChangeIso W' h).hom ≫ sectionMap f U := by
  ext : 1
  apply pushout.hom_ext
  · simpa [sectionBaseChangeIso, Under.pushout, Category.assoc] using sectionMap_restrict f h
  · simp [sectionBaseChangeIso, Under.pushout, Category.assoc]

/-- Actual affine section base change identifies the two parallel-arrow diagrams. -/
def baseChangedDiagramIso {U V : X.affineOpens} (h : U ≤ V) :
    parallelPair (sectionMap a V) (sectionMap b V) ⋙ Under.pushout (baseRestrict h) ≅
      parallelPair (sectionMap a U) (sectionMap b U) :=
  parallelPairIsoMk (sectionBaseChangeIso Y h) (sectionBaseChangeIso Z h)
    (sectionBaseChangeIso_naturality a h) (sectionBaseChangeIso_naturality b h)

/-- Both directions use actual equalizer lifts and actual section base-change isomorphisms. -/
def algebraBaseChangeIso {U V : X.affineOpens} (h : U ≤ V) :
    (Under.pushout (baseRestrict h)).obj (algebra a b V) ≅ algebra a b U :=
  IsLimit.conePointsIsoOfNatIso (baseChangedAlgebraIsLimit a b h)
    (algebraIsLimit a b U) (baseChangedDiagramIso a b h)

/-- The underlying actual ring isomorphism for equalizer base change. -/
def ringBaseChangeIso {U V : X.affineOpens} (h : U ≤ V) :
    pushout (algebra a b V).hom (baseRestrict h) ≅ ring a b U :=
  (Under.forget _).mapIso (algebraBaseChangeIso a b h)

/-- The equalizer restriction square has actual pushout desc data. -/
theorem algebraPushout {U V : X.affineOpens} (h : U ≤ V) :
    IsPushout (algebra a b V).hom (baseRestrict h)
      (restrict a b h) (algebra a b U).hom :=
  (IsPushout.of_hasPushout (algebra a b V).hom (baseRestrict h)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (ringBaseChangeIso a b h)
    rfl rfl
    (by
      letI : Mono (inclusion a b U) := ConcreteCategory.mono_of_injective _
        (fun _ _ he ↦ Subtype.ext he)
      apply (cancel_mono (inclusion a b U)).1
      have he := congrArg (fun f ↦ f.right)
        (IsLimit.conePointsIsoOfNatIso_hom_comp (baseChangedAlgebraIsLimit a b h)
          (algebraIsLimit a b U) (baseChangedDiagramIso a b h) WalkingParallelPair.zero)
      change (ringBaseChangeIso a b h).hom ≫ inclusion a b U =
        ((Under.pushout (baseRestrict h)).map
          (CommRingCat.Under.equalizerFork (sectionMap a V) (sectionMap b V)).ι).right ≫
            (sectionBaseChangeIso Y h).hom.right at he
      rw [Category.assoc, he]
      change pushout.inl _ _ ≫
        pushout.desc (inclusion a b V ≫ pushout.inl _ _) (pushout.inr _ _) _ ≫
          (sectionPushout Y h).isoPushout.inv = _
      rw [pushout.inl_desc_assoc, Category.assoc, (sectionPushout Y h).inl_isoPushout_inv]
      rfl)
    (by
      simpa [ringBaseChangeIso, Under.pushout] using (algebraBaseChangeIso a b h).hom.w)

/-- The affine quotient transition square carries the concrete native pullback lift. -/
theorem chartPullback {U V : X.affineOpens} (h : U ≤ V) :
    IsPullback (Spec.map (restrict a b h))
      (Spec.map (algebra a b U).hom ≫ (U : X.Opens).toScheme.isoSpec.inv)
      (Spec.map (algebra a b V).hom ≫ (V : X.Opens).toScheme.isoSpec.inv) (X.homOfLE h) := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  letI : IsAffine (V : X.Opens).toScheme := V.property
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (algebraPushout a b h)).of_iso
    (Iso.refl _) (Iso.refl _) (U : X.Opens).toScheme.isoSpec.symm (V : X.Opens).toScheme.isoSpec.symm
    rfl rfl (by simp) (by
      simpa only [baseRestrict, baseRing, Iso.symm_hom, Category.id_comp] using
        Scheme.isoSpec_inv_naturality (X.homOfLE h))

/-- The spectra of the literal equalizer rings, glued with actual transition lifts. -/
def gluingData : X.directedAffineCover.RelativeGluingData where
  functor :=
    { obj := fun (U : X.affineOpens) ↦ Spec (ring a b (U : X.Opens))
      map := fun {U V : X.affineOpens} h ↦ Spec.map (restrict a b (leOfHom h))
      map_id := by
        intro U
        change Spec.map (restrict a b (le_refl (U : X.affineOpens).val)) = 𝟙 _
        rw [restrict_id]
        exact Spec.map_id _
      map_comp := by
        intro U V W h k
        rw [show leOfHom (h ≫ k) = (leOfHom h).trans (leOfHom k) from rfl,
          restrict_comp, Spec.map_comp] }
  natTrans :=
    { app := fun (U : X.affineOpens) ↦
        letI : IsAffine (U : X.Opens).toScheme := U.property
        Spec.map (algebra a b (U : X.Opens)).hom ≫ (U : X.Opens).toScheme.isoSpec.inv
      naturality := by
        intro U V h
        change ↥X.affineOpens at U V
        change Spec.map (restrict a b (leOfHom h)) ≫
            (Spec.map (algebra a b V).hom ≫ (V : X.Opens).toScheme.isoSpec.inv) =
          (Spec.map (algebra a b U).hom ≫ (U : X.Opens).toScheme.isoSpec.inv) ≫
            X.homOfLE (leOfHom h)
        rw [← Spec.map_comp_assoc, (algebraPushout a b (leOfHom h)).w,
          Spec.map_comp_assoc]
        simp only [baseRestrict, Scheme.isoSpec_inv_naturality, Category.assoc] }
  equifibered := fun {U V : X.affineOpens} h ↦ chartPullback a b (leOfHom h)

/-- The actual affine-glued coequalizer scheme. -/
abbrev scheme : Scheme.{u} := (gluingData a b).glued

/-- Its actual structural morphism, descended from the affine structure maps. -/
def toBase : scheme a b ⟶ X := (gluingData a b).toBase

/-- The affine inverse-image chart identification from actual native open gluing. -/
def localIso (U : X.affineOpens) :
    ((toBase a b) ⁻¹ᵁ (U : X.Opens)).toScheme ≅ Spec (ring a b U) :=
  (scheme a b).isoOfEq
      (by
        have h := (gluingData a b).toBase_preimage_eq_opensRange_ι U
        change (toBase a b) ⁻¹ᵁ (U : X.Opens).ι.opensRange = _ at h
        rw [Scheme.Opens.opensRange_ι] at h
        exact h) ≪≫
    (colimit.ι (gluingData a b).functor U).isoOpensRange.symm

/-- The quotient's affine inverses are supplied by the native glued chart isomorphisms. -/
theorem isAffineHom : IsAffineHom (toBase a b) where
  isAffine_preimage U hU :=
    letI := (localIso a b ⟨U, hU⟩).isIso_hom
    IsAffine.of_isIso (localIso a b ⟨U, hU⟩).hom

/-- The equalizer subring inherits integrality from the finite section algebra. -/
theorem algebra_isIntegral (U : X.affineOpens) :
    (algebra a b U).hom.hom.IsIntegral := by
  letI : IsFinite Y.hom := Y.prop.1
  have h := (structureMap Y U).finite_appTop.to_isIntegral
  have hw : (inclusion a b U).hom.comp (algebra a b U).hom.hom =
      (sectionAlgebra Y U).hom.hom :=
    congrArg (fun f ↦ f.hom)
      (CommRingCat.Under.equalizerFork (sectionMap a U) (sectionMap b U)).ι.w
  intro s
  apply RingHom.IsIntegralElem.of_map (g := (inclusion a b U).hom)
    (fun _ _ he ↦ Subtype.ext he)
  rw [hw]
  exact h s.val

/-- Étaleness can be checked on a jointly surjective étale family.
This uses the proved fppf descent theorem, with the disjoint union of the family. -/
theorem etale_of_cover {A B : Scheme.{u}} (f : A ⟶ B)
    (𝒰 : B.Cover.{u} (Scheme.precoverage @Etale))
    (h : ∀ i, Etale (pullback.snd f (𝒰.f i))) : Etale f := by
  let p : (∐ 𝒰.X) ⟶ B := Sigma.desc 𝒰.f
  letI : Etale p := IsZariskiLocalAtSource.sigmaDesc 𝒰.map_prop
  letI : Surjective p := ⟨fun x ↦ by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact ⟨Sigma.ι 𝒰.X i y, by simp [p, ← Scheme.Hom.comp_apply]⟩⟩
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (g := p) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  apply IsZariskiLocalAtSource.of_openCover
    ((sigmaOpenCover 𝒰.X).pullback₁ (pullback.snd f p))
  intro i
  have hp := (IsPullback.of_hasPullback (pullback.snd f p) (Sigma.ι 𝒰.X i)).paste_horiz
    (IsPullback.of_hasPullback f p)
  dsimp only [p] at hp
  simp only [Sigma.ι_desc] at hp
  letI := h i
  letI : Etale (pullback.snd (pullback.snd f p) (Sigma.ι 𝒰.X i)) := by
    rw [← hp.isoPullback_hom_snd]
    infer_instance
  change Etale (pullback.fst (pullback.snd f p) (Sigma.ι 𝒰.X i) ≫ pullback.snd f p)
  rw [pullback.condition]
  infer_instance

/-- The constant-function algebra on a finite set is étale over its coefficient ring. -/
theorem constantFunction_etale (R : CommRingCat.{u}) (T : Type u) [Finite T] :
    Etale (Spec.map (CommRingCat.ofHom
      (RingHom.pi (fun _ : T ↦ RingHom.id R)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  change (algebraMap R (T → R)).Etale
  rw [RingHom.etale_algebraMap]
  infer_instance

/-- Each literal equalizer chart becomes a finite product algebra on the splitting cover. -/
theorem splitChart_etale (U : X.affineOpens) (n m : ℕ)
    (α β : ULift.{u} (Fin m) → ULift.{u} (Fin n))
    (V : (CommonSplitting.refinement (restrictedHom a U) (restrictedHom b U)
      n m α β).toScheme.affineOpens) :
    Etale (Spec.map (pushout.inr (algebra a b U).hom
      (CommonSplitting.affineToBase (restrictedHom a U) (restrictedHom b U)
        n m α β V).appTop)) := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  let e := CommonSplitting.baseChangedLocalModelUnderIso
    (restrictedHom a U) (restrictedHom b U) n m α β V
  have hw := e.hom.w
  change pushout.inr _ _ ≫ e.hom.right = CommRingCat.ofHom (RingHom.pi
    (fun _ : SplitFunctions.quotientIndex α β ↦ RingHom.id
      Γ(CommonSplitting.affineChart (restrictedHom a U) (restrictedHom b U) n m α β V, ⊤))) at hw
  have he := constantFunction_etale
    Γ(CommonSplitting.affineChart (restrictedHom a U) (restrictedHom b U) n m α β V, ⊤)
    (SplitFunctions.quotientIndex α β)
  rw [← hw, Spec.map_comp] at he
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) _ _).mp he

/-- Étaleness of the structural map of an original affine equalizer chart. -/
theorem chart_etale (U : X.affineOpens) :
    Etale ((gluingData a b).natTrans.app U) := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  apply etale_of_cover _ (splitCover a b U)
  rintro ⟨⟨n, m⟩, ⟨α, β⟩, V⟩
  let S := CommonSplitting.affineChart (restrictedHom a U) (restrictedHom b U) n m α β V
  let g := CommonSplitting.affineToBase (restrictedHom a U) (restrictedHom b U) n m α β V
  letI : IsAffine S := inferInstanceAs (IsAffine
    (CommonSplitting.affineChart (restrictedHom a U) (restrictedHom b U) n m α β V))
  have hp : IsPullback (Spec.map (pushout.inl (algebra a b U).hom g.appTop))
      (Spec.map (pushout.inr (algebra a b U).hom g.appTop) ≫ S.isoSpec.inv)
      ((gluingData a b).natTrans.app U) g :=
    (isPullback_SpecMap_pushout (algebra a b U).hom g.appTop).of_iso
      (Iso.refl _) (Iso.refl _) S.isoSpec.symm (U : X.Opens).toScheme.isoSpec.symm
      (by simp) (by simp) (by simp [gluingData])
      (by simpa using Scheme.isoSpec_inv_naturality g)
  letI := splitChart_etale a b U n m α β V
  letI : Etale (Spec.map (pushout.inr (algebra a b U).hom g.appTop) ≫
      S.isoSpec.inv) := by infer_instance
  change Etale (pullback.snd ((gluingData a b).natTrans.app U) g)
  rw [← hp.isoPullback_inv_snd]
  infer_instance

/-- The section equalizer is étale, by the actual local split-product computation. -/
theorem etale : Etale (toBase a b) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @Etale) X.directedAffineCover
  intro U
  change X.affineOpens at U
  change Etale (pullback.snd (toBase a b) (U : X.Opens).ι)
  letI := chart_etale a b U
  have hp : IsPullback (colimit.ι (gluingData a b).functor U)
      ((gluingData a b).natTrans.app U) (toBase a b) (U : X.Opens).ι :=
    ((gluingData a b).isPullback_natTrans_ι_toBase U).flip
  rw [← hp.isoPullback_inv_snd]
  infer_instance

/-- Integrality of the section equalizer and étale finite type imply finiteness. -/
theorem finite_app (U : X.Opens) (hU : IsAffineOpen U) :
    ((toBase a b).app U).hom.Finite := by
  letI : Etale (toBase a b) := etale a b
  have hIntegral : IsIntegralHom (toBase a b) := by
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsIntegralHom) X.directedAffineCover
    intro V
    change X.affineOpens at V
    change IsIntegralHom (pullback.snd (toBase a b) (V : X.Opens).ι)
    letI : IsIntegralHom (Spec.map (algebra a b V).hom) :=
      IsIntegralHom.SpecMap_iff.mpr (algebra_isIntegral a b V)
    letI : IsIntegralHom ((gluingData a b).natTrans.app V) := by
      change IsIntegralHom (Spec.map (algebra a b V).hom ≫
        (V : X.Opens).toScheme.isoSpec.inv)
      infer_instance
    have h : IsPullback (colimit.ι (gluingData a b).functor V)
        ((gluingData a b).natTrans.app V) (toBase a b) (V : X.Opens).ι :=
      ((gluingData a b).isPullback_natTrans_ι_toBase V).flip
    rw [← h.isoPullback_inv_snd]
    infer_instance
  letI : IsFinite (toBase a b) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hIntegral, inferInstance⟩
  exact (toBase a b).finite_app U hU

/-- Finiteness stores the already constructed affine inverse data. -/
theorem isFinite : IsFinite (toBase a b) where
  toIsAffineHom := isAffineHom a b
  finite_app := finite_app a b

/-- The actual finite étale coequalizer object. -/
def obj : FiniteEtale X :=
  MorphismProperty.Over.mk _ (toBase a b) ⟨isFinite a b, etale a b⟩

/-- The quotient map on the pullback of one affine base chart. -/
def quotientChart (U : X.affineOpens) :
    pullback Y.hom (U : X.Opens).ι ⟶ scheme a b :=
  (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
    (preimage Y U).toScheme.toSpecΓ ≫
      Spec.map (inclusion a b U) ≫ colimit.ι (gluingData a b).functor U

/-- The explicit affine quotient map commutes with the structural map to the base. -/
theorem quotientChart_toBase (U : X.affineOpens) :
    quotientChart a b U ≫ toBase a b = pullback.fst Y.hom (U : X.Opens).ι ≫ Y.hom := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  have hw : (algebra a b U).hom ≫ inclusion a b U = (sectionAlgebra Y U).hom :=
    (CommRingCat.Under.equalizerFork (sectionMap a U) (sectionMap b U)).ι.w
  change (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
    (preimage Y U).toScheme.toSpecΓ ≫ Spec.map (inclusion a b U) ≫
      colimit.ι (gluingData a b).functor U ≫ (gluingData a b).toBase = _
  rw [(gluingData a b).ι_toBase]
  change (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
    (preimage Y U).toScheme.toSpecΓ ≫ Spec.map (inclusion a b U) ≫
      Spec.map (algebra a b U).hom ≫ (U : X.Opens).toScheme.isoSpec.inv ≫ (U : X.Opens).ι = _
  rw [← Spec.map_comp_assoc, hw]
  change (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
    (preimage Y U).toScheme.toSpecΓ ≫ Spec.map (structureMap Y U).appTop ≫
      (U : X.Opens).toScheme.isoSpec.inv ≫ (U : X.Opens).ι = _
  rw [← Scheme.toSpecΓ_naturality_assoc (structureMap Y U),
    Scheme.toSpecΓ_isoSpec_inv_assoc, ← Category.assoc]
  exact (congrArg (fun f ↦ f ≫ (U : X.Opens).ι)
    (pullbackRestrictIsoRestrict_hom_morphismRestrict Y.hom (U : X.Opens))).trans
      pullback.condition.symm

-- Supply the native instance explicitly: synthesis does not unfold the structural
-- morphism's codomain through the property-restricted over category here.
local instance quotientCoverLocallyDirected :
    Scheme.Cover.LocallyDirected (X.directedAffineCover.pullback₁ Y.hom) :=
  Scheme.Cover.locallyDirectedPullbackCover X.directedAffineCover Y.hom

/-- The affine quotient maps commute with the transitions in the pulled-back cover. -/
theorem quotientChart_naturality {U V : X.affineOpens} (k : U ⟶ V) :
    Scheme.Cover.trans (X.directedAffineCover.pullback₁ Y.hom) k ≫ quotientChart a b V =
      quotientChart a b U := by
  have hmap : Scheme.Cover.trans (X.directedAffineCover.pullback₁ Y.hom) k ≫
      (pullbackRestrictIsoRestrict Y.hom (V : X.Opens)).hom =
        (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
          Y.left.homOfLE (Y.hom.preimage_mono (leOfHom k)) := by
    apply (cancel_mono (preimage Y V).ι).1
    have ht := Scheme.Cover.trans_map (X.directedAffineCover.pullback₁ Y.hom) k
    change Scheme.Cover.trans (X.directedAffineCover.pullback₁ Y.hom) k ≫
      pullback.fst Y.hom (V : X.Opens).ι = pullback.fst Y.hom (U : X.Opens).ι at ht
    simpa only [Category.assoc, Scheme.homOfLE_ι,
      pullbackRestrictIsoRestrict_hom_ι] using ht
  have he : inclusion a b V ≫ sectionRestrict Y (leOfHom k) =
      restrict a b (leOfHom k) ≫ inclusion a b U := by
    ext s
    rfl
  dsimp only [quotientChart]
  rw [← Category.assoc, hmap]
  simp only [Category.assoc]
  erw [Scheme.toSpecΓ_naturality_assoc]
  change (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
    (preimage Y U).toScheme.toSpecΓ ≫ Spec.map (sectionRestrict Y (leOfHom k)) ≫
      Spec.map (inclusion a b V) ≫ colimit.ι (gluingData a b).functor V = _
  rw [← Spec.map_comp_assoc, he, Spec.map_comp_assoc]
  change (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom ≫
    (preimage Y U).toScheme.toSpecΓ ≫ Spec.map (inclusion a b U) ≫
      ((gluingData a b).functor.map k ≫ colimit.ι (gluingData a b).functor V) = _
  rw [colimit.w]

/-- The local quotient maps agree on intersections of the pulled-back affine charts. -/
theorem quotientChart_compatible (U V : X.affineOpens) :
    pullback.fst ((X.directedAffineCover.pullback₁ Y.hom).f U)
        ((X.directedAffineCover.pullback₁ Y.hom).f V) ≫ quotientChart a b U =
      pullback.snd _ _ ≫ quotientChart a b V := by
  apply Scheme.Cover.hom_ext (Scheme.Cover.intersectionOfLocallyDirected
    (X.directedAffineCover.pullback₁ Y.hom) U V)
  intro k
  simp [quotientChart_naturality]

/-- Glue the literal equalizer-inclusion maps to the quotient scheme map. -/
def quotient : Y.left ⟶ scheme a b :=
  Scheme.Cover.glueMorphisms (X.directedAffineCover.pullback₁ Y.hom)
    (fun (U : X.affineOpens) ↦ quotientChart a b U) (quotientChart_compatible a b)

/-- The actual quotient morphism in the finite étale category. -/
def π : Y ⟶ obj a b :=
  MorphismProperty.Over.homMk (quotient a b) (by
    apply Scheme.Cover.hom_ext (X.directedAffineCover.pullback₁ Y.hom)
    intro U
    change (X.directedAffineCover.pullback₁ Y.hom).f U ≫
      quotient a b ≫ toBase a b = _
    dsimp only [quotient]
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact quotientChart_toBase a b U)

/-- Equalizing maps give section maps into the literal subring by codomain restriction. -/
theorem descRingHom_mem {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    (U : X.Opens) (s : sectionRing W U) :
    (sectionMap a U).right ((sectionMap h U).right s) =
      (sectionMap b U).right ((sectionMap h U).right s) := by
  have heq := congrArg (fun f ↦ (sectionMap f U).right) hab
  rw [sectionMap_comp, sectionMap_comp] at heq
  exact congrArg (fun f ↦ f s) heq

/-- Factor the actual section map through the equalizer using the supplied equality. -/
def descRingHom {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    (U : X.Opens) : sectionRing W U ⟶ ring a b U :=
  CommRingCat.ofHom
    { toFun := fun s ↦ ⟨(sectionMap h U).right s, descRingHom_mem a b h hab U s⟩
      map_one' := by apply Subtype.ext; exact map_one _
      map_mul' := by intro x y; apply Subtype.ext; exact map_mul _ _ _
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := by intro x y; apply Subtype.ext; exact map_add _ _ _ }

/-- Factoring section maps through the equalizer commutes with restriction. -/
theorem descRingHom_restrict {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    {U V : X.Opens} (k : U ≤ V) :
    descRingHom a b h hab V ≫ restrict a b k =
      sectionRestrict W k ≫ descRingHom a b h hab U := by
  ext s
  apply Subtype.ext
  exact congrArg (fun f ↦ f s) (sectionMap_restrict h k)

/-- The section factorization retains its algebra structure over the base. -/
theorem descRingHom_base {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    (U : X.Opens) :
    (sectionAlgebra W U).hom ≫ descRingHom a b h hab U = (algebra a b U).hom := by
  ext s
  apply Subtype.ext
  exact congrArg (fun f ↦ f s) (sectionMap h U).w

/-- Descend on each affine chart using the native affine inverse of the given target. -/
def descChart {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    (U : X.affineOpens) : Spec (ring a b U) ⟶ W.left :=
  Spec.map (descRingHom a b h hab U) ≫
    (preimage W U).toScheme.isoSpec.inv ≫ (preimage W U).ι

/-- Each affine descent map commutes with the structural maps to the base. -/
theorem descChart_toBase {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    (U : X.affineOpens) :
    descChart a b h hab U ≫ W.hom =
      (gluingData a b).natTrans.app U ≫ (U : X.Opens).ι := by
  letI : IsAffine (U : X.Opens).toScheme := U.property
  change Spec.map (descRingHom a b h hab U) ≫
    (preimage W U).toScheme.isoSpec.inv ≫ (preimage W U).ι ≫ W.hom = _
  rw [← morphismRestrict_ι, ← Scheme.isoSpec_inv_naturality_assoc,
    ← Spec.map_comp_assoc]
  change Spec.map ((sectionAlgebra W U).hom ≫ descRingHom a b h hab U) ≫
    (U : X.Opens).toScheme.isoSpec.inv ≫ (U : X.Opens).ι = _
  rw [descRingHom_base]
  rfl

/-- Compatible affine universal maps form the actual descent cocone. -/
def descCocone {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h) :
    Cocone (gluingData a b).functor where
  pt := W.left
  ι :=
    { app := fun (U : X.affineOpens) ↦ descChart a b h hab U
      naturality := by
        intro U V k
        change ↥X.affineOpens at U V
        change Spec.map (restrict a b (leOfHom k)) ≫ descChart a b h hab V =
          descChart a b h hab U ≫ 𝟙 _
        rw [Category.comp_id]
        dsimp [descChart]
        rw [← Spec.map_comp_assoc, descRingHom_restrict, Spec.map_comp_assoc]
        simp only [sectionRestrict, Scheme.isoSpec_inv_naturality_assoc, Scheme.homOfLE_ι] }

/-- The universal coequalizer map is the actual scheme colimit descent. -/
def desc {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h) : obj a b ⟶ W :=
  MorphismProperty.Over.homMk (colimit.desc _ (descCocone a b h hab)) (by
    apply colimit.hom_ext
    intro U
    change colimit.ι (gluingData a b).functor U ≫
      colimit.desc _ (descCocone a b h hab) ≫ W.hom =
        colimit.ι (gluingData a b).functor U ≫ (gluingData a b).toBase
    rw [colimit.ι_desc_assoc, (gluingData a b).ι_toBase]
    exact descChart_toBase a b h hab U)

/-- Restricting the glued quotient to a base chart recovers the equalizer inclusion. -/
@[reassoc]
theorem quotient_restrict (U : X.affineOpens) :
    (preimage Y U).ι ≫ quotient a b =
      (preimage Y U).toScheme.toSpecΓ ≫ Spec.map (inclusion a b U) ≫
        colimit.ι (gluingData a b).functor U := by
  apply (cancel_epi (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom).1
  rw [← Category.assoc, pullbackRestrictIsoRestrict_hom_ι]
  exact Scheme.Cover.ι_glueMorphisms (X.directedAffineCover.pullback₁ Y.hom) _ _ U

/-- The quotient leg equalizes the original two arrows. -/
theorem condition : a ≫ π a b = b ≫ π a b := by
  apply MorphismProperty.Over.Hom.ext
  apply Scheme.Cover.hom_ext (X.directedAffineCover.pullback₁ Z.hom)
  intro U
  change X.affineOpens at U
  have hres (f : Z ⟶ Y) :
      (X.directedAffineCover.pullback₁ Z.hom).f U ≫ f.left =
        (pullbackRestrictIsoRestrict Z.hom (U : X.Opens)).hom ≫
          restrictHom f U ≫ (preimage Y U).ι := by
    simp only [restrictHom, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, pullbackRestrictIsoRestrict_hom_ι]
    rfl
  change (X.directedAffineCover.pullback₁ Z.hom).f U ≫ a.left ≫ quotient a b =
    (X.directedAffineCover.pullback₁ Z.hom).f U ≫ b.left ≫ quotient a b
  rw [← Category.assoc, ← Category.assoc, hres a, hres b]
  simp only [Category.assoc, quotient_restrict]
  erw [Scheme.toSpecΓ_naturality_assoc (restrictHom a U),
    Scheme.toSpecΓ_naturality_assoc (restrictHom b U)]
  have he := congrArg (fun f ↦ f.right)
    (CommRingCat.Under.equalizerFork (sectionMap a U) (sectionMap b U)).condition
  change inclusion a b U ≫ (restrictHom a U).appTop =
    inclusion a b U ≫ (restrictHom b U).appTop at he
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, he]

/-- The literal equalizer inclusion detects maps from its spectrum to an affine target. -/
theorem inclusion_spec_hom_ext (U : X.Opens) {T : Scheme.{u}} [IsAffine T]
    {f g : Spec (ring a b U) ⟶ T}
    (h : Spec.map (inclusion a b U) ≫ f = Spec.map (inclusion a b U) ≫ g) : f = g := by
  letI : Mono (inclusion a b U) := ConcreteCategory.mono_of_injective _
    (fun _ _ he ↦ Subtype.ext he)
  apply ext_of_isAffine
  apply (cancel_mono (Scheme.ΓSpecIso (ring a b U)).hom).1
  apply (cancel_mono (inclusion a b U)).1
  have he := congrArg (fun q ↦ q.appTop ≫ (Scheme.ΓSpecIso (sectionRing Y U)).hom) h
  simpa only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality] using he

/-- A map from the quotient to a finite étale target is determined by its composite with `π`. -/
theorem π_hom_ext {W : FiniteEtale X} {m n : obj a b ⟶ W}
    (hm : π a b ≫ m = π a b ≫ n) : m = n := by
  apply MorphismProperty.Over.Hom.ext
  apply colimit.hom_ext
  intro U
  change X.affineOpens at U
  let q := colimit.ι (gluingData a b).functor U
  let f (m : obj a b ⟶ W) : Spec (ring a b U) ⟶ (preimage W U).toScheme :=
    pullback.lift (q ≫ m.left) ((gluingData a b).natTrans.app U) (by
      rw [Category.assoc, MorphismProperty.Over.w m]
      exact (gluingData a b).ι_toBase U) ≫
        (pullbackRestrictIsoRestrict W.hom (U : X.Opens)).hom
  have hf (m : obj a b ⟶ W) : f m ≫ (preimage W U).ι = q ≫ m.left := by
    dsimp only [f]
    rw [Category.assoc, pullbackRestrictIsoRestrict_hom_ι, pullback.lift_fst]
  change q ≫ m.left = q ≫ n.left
  rw [← hf m, ← hf n]
  suffices f m = f n by rw [this]
  letI : IsAffine (preimage W U).toScheme := preimageIsAffine W U
  apply inclusion_spec_hom_ext a b U
  letI : IsAffine (preimage Y U).toScheme := preimageIsAffine Y U
  apply (cancel_epi (preimage Y U).toScheme.toSpecΓ).1
  apply (cancel_mono (preimage W U).ι).1
  simp only [Category.assoc, hf]
  have he := congrArg (fun r ↦ (preimage Y U).ι ≫ r.left) hm
  change (preimage Y U).ι ≫ quotient a b ≫ m.left =
    (preimage Y U).ι ≫ quotient a b ≫ n.left at he
  simpa only [quotient_restrict_assoc, Category.assoc] using he

/-- The cofork retains the literal equalizer quotient object and leg. -/
def cofork : Cofork a b := Cofork.ofπ (π a b) (condition a b)

/-- The explicit descent factors every equalizing cofork through the quotient leg. -/
theorem π_desc_cofork (c : Cofork a b) :
    π a b ≫ desc a b c.π c.condition = c.π := by
  apply MorphismProperty.Over.Hom.ext
  apply Scheme.Cover.hom_ext (X.directedAffineCover.pullback₁ Y.hom)
  intro U
  change (X.directedAffineCover.pullback₁ Y.hom).f U ≫
    (π a b).left ≫ (desc a b c.π c.condition).left =
      (X.directedAffineCover.pullback₁ Y.hom).f U ≫ c.π.left
  simp only [π, quotient, Scheme.Cover.ι_glueMorphisms_assoc, quotientChart, desc,
    colimit.ι_desc]
  let U' : X.Opens := U.1
  let W' : FiniteEtale X := c.pt
  letI : IsAffine (preimage W' U').toScheme := preimageIsAffine W' U
  have he : descRingHom a b c.π c.condition U' ≫ inclusion a b U' =
      (restrictHom c.π U').appTop := by
    ext s
    rfl
  have hlocal :
      (pullbackRestrictIsoRestrict Y.hom U').hom ≫
          (preimage Y U').toScheme.toSpecΓ ≫
          Spec.map (inclusion a b U') ≫
          Spec.map (descRingHom a b c.π c.condition U') ≫
          (preimage W' U').toScheme.isoSpec.inv =
        (pullbackRestrictIsoRestrict Y.hom U').hom ≫
          restrictHom c.π U' := by
    have hinner :
        (preimage Y U').toScheme.toSpecΓ ≫
            Spec.map (inclusion a b U') ≫
            Spec.map (descRingHom a b c.π c.condition U') ≫
            (preimage W' U').toScheme.isoSpec.inv =
          restrictHom c.π U' := by
      rw [← Spec.map_comp_assoc, he,
        Scheme.isoSpec_inv_naturality, ← Category.assoc,
        Scheme.toSpecΓ_isoSpec_inv, Category.id_comp]
    simpa only [Category.assoc] using congrArg
      (fun q ↦ (pullbackRestrictIsoRestrict Y.hom U').hom ≫ q) hinner
  have hsource :
      (pullbackRestrictIsoRestrict Y.hom U').hom ≫
          restrictHom c.π U' ≫ (preimage W' U').ι =
        (X.directedAffineCover.pullback₁ Y.hom).f U ≫ c.π.left := by
    let e : preimage Y U' ≤ c.π.left ⁻¹ᵁ preimage W' U' := by
      change Y.hom ⁻¹ᵁ U' ≤ (c.π.left ≫ W'.hom) ⁻¹ᵁ U'
      rw [MorphismProperty.Over.w c.π]
    change (pullbackRestrictIsoRestrict Y.hom U').hom ≫
      c.π.left.resLE (preimage W' U') (preimage Y U') e ≫
        (preimage W' U').ι =
      (X.directedAffineCover.pullback₁ Y.hom).f U ≫ c.π.left
    have hres := Scheme.Hom.resLE_comp_ι c.π.left
      (U := preimage W' U') (V := preimage Y U') e
    have hres' : c.π.left.resLE (preimage W' U') (preimage Y U') e ≫
        (preimage W' U').ι = (preimage Y U').ι ≫ c.π.left := by
      exact hres
    have hpi :
        (pullbackRestrictIsoRestrict Y.hom U').hom ≫
            (preimage Y U').ι = pullback.fst Y.hom U'.ι :=
      pullbackRestrictIsoRestrict_hom_ι Y.hom U'
    calc
      _ = (pullbackRestrictIsoRestrict Y.hom U').hom ≫
            (c.π.left.resLE (preimage W' U') (preimage Y U') e ≫
              (preimage W' U').ι) := by simp [Category.assoc]
      _ = (pullbackRestrictIsoRestrict Y.hom U').hom ≫
            ((preimage Y U').ι ≫ c.π.left) := by
        simpa only [Category.assoc] using congrArg
          (fun q ↦ (pullbackRestrictIsoRestrict Y.hom U').hom ≫ q) hres'
      _ = pullback.fst Y.hom U'.ι ≫ c.π.left := by
        simpa only [Category.assoc] using congrArg (fun q ↦ q ≫ c.π.left) hpi
      _ = (X.directedAffineCover.pullback₁ Y.hom).f U ≫ c.π.left := by rfl
  have hlocal' := congrArg (fun q ↦ q ≫ (preimage W' U').ι) hlocal
  convert hlocal'.trans hsource using 1 <;>
    simp [U', W', quotientChart, descChart, Category.assoc] <;> rfl

/-- The universal desc is the actual affine section factorization. -/
def isColimit : IsColimit (cofork a b) :=
  Cofork.IsColimit.mk _ (fun c ↦ desc a b c.π c.condition)
    (π_desc_cofork a b)
    (by
      intro c m hm
      apply π_hom_ext a b
      exact hm.trans (π_desc_cofork a b c).symm)

/-- On each quotient chart the universal map is the explicit contravariant ring map. -/
theorem ι_desc {W : FiniteEtale X} (h : Y ⟶ W) (hab : a ≫ h = b ≫ h)
    (U : X.affineOpens) :
    colimit.ι (gluingData a b).functor U ≫ (desc a b h hab).left =
      descChart a b h hab U := by
  exact colimit.ι_desc (descCocone a b h hab) U

end Coequalizer

/-- Finite étale coequalizers have actual affine-glued objects and desc maps. -/
instance hasCoequalizer {Z Y : FiniteEtale X} (a b : Z ⟶ Y) : HasCoequalizer a b :=
  ⟨⟨_, Coequalizer.isColimit a b⟩⟩

/-- The parallel-pair instances retain the explicit coequalizer cocones. -/
instance hasCoequalizers : HasCoequalizers (FiniteEtale X) :=
  hasCoequalizers_of_hasColimit_parallelPair (FiniteEtale X)

namespace FiniteGroupQuotient

variable {G : Type u} [Group G] [Finite G] (F : SingleObj G ⥤ FiniteEtale X)

/-- The underlying finite étale scheme of the action. -/
abbrev object : FiniteEtale X := F.obj (SingleObj.star G)

/-- One copy of the acted-on scheme for every group element. -/
def relations : FiniteEtale X := coproduct (fun _ : G ↦ object F)

/-- The action map from the actual finite disjoint union. -/
def action : relations F ⟶ object F :=
  coproductDesc (fun _ : G ↦ object F) (fun g ↦ F.map g)

/-- The projection map from the same finite disjoint union. -/
def projection : relations F ⟶ object F :=
  coproductDesc (fun _ : G ↦ object F) (fun _ ↦ 𝟙 (object F))

/-- The actual quotient cocone has the section-equalizer coequalizer as its vertex. -/
def cocone : Cocone F where
  pt := Coequalizer.obj (action F) (projection F)
  ι :=
    { app := fun j ↦ by
        cases j
        exact Coequalizer.π (action F) (projection F)
      naturality := by
        intro i j g
        cases i
        cases j
        simp only [Functor.const_obj_map, Category.comp_id]
        have hc := congrArg
          (fun f ↦ coproductι (fun _ : G ↦ object F) g ≫ f)
          (Coequalizer.condition (action F) (projection F))
        simp only [← Category.assoc, action, projection, coproductι_desc,
          Category.id_comp] at hc
        apply MorphismProperty.Over.Hom.ext
        change (F.map g).left ≫ (Coequalizer.π (action F) (projection F)).left =
          (Coequalizer.π (action F) (projection F)).left ≫ 𝟙 _
        rw [Category.comp_id]
        exact congrArg (fun f ↦ f.left) hc }

/-- The supplied action cocone gives the precise equalizing condition for descent. -/
theorem descCondition (c : Cocone F) :
    action F ≫ c.ι.app (SingleObj.star G) =
      projection F ≫ c.ι.app (SingleObj.star G) := by
  apply Cofan.IsColimit.hom_ext (coproductIsColimit (fun _ : G ↦ object F))
  intro g
  change coproductι (fun _ : G ↦ object F) g ≫ (action F ≫ _) =
    coproductι (fun _ : G ↦ object F) g ≫ (projection F ≫ _)
  simp only [← Category.assoc, action, projection, coproductι_desc, Category.id_comp]
  simpa only [Category.comp_id] using
    c.w (show SingleObj.star G ⟶ SingleObj.star G from g)

/-- Descend an invariant map through the actual section-equalizer quotient. -/
def isColimit : IsColimit (cocone F) where
  desc c := Coequalizer.desc (action F) (projection F)
    (c.ι.app (SingleObj.star G)) (descCondition F c)
  fac := by
    intro c j
    cases j
    exact (Coequalizer.isColimit (action F) (projection F)).fac
      (Cofork.ofπ (c.ι.app (SingleObj.star G)) (descCondition F c)) WalkingParallelPair.one
  uniq := by
    intro c m hm
    apply Cofork.IsColimit.hom_ext (Coequalizer.isColimit (action F) (projection F))
    exact (hm (SingleObj.star G)).trans
      ((Coequalizer.isColimit (action F) (projection F)).fac
        (Cofork.ofπ (c.ι.app (SingleObj.star G)) (descCondition F c))
        WalkingParallelPair.one).symm

end FiniteGroupQuotient

/-- Actual finite-group quotient cocones use the group-action coproduct and coequalizer. -/
def finiteGroupQuotientCocone {G : Type u} [Group G] [Finite G]
    (F : SingleObj G ⥤ FiniteEtale X) : ColimitCocone F :=
  ⟨FiniteGroupQuotient.cocone F, FiniteGroupQuotient.isColimit F⟩

end AlgebraicGeometry.Scheme.FiniteEtale

namespace AlgebraicGeometry.Scheme

/-- Finite colimits are constructed from the actual disjoint unions and section equalizers. -/
instance finiteEtale_hasFiniteColimits (X : Scheme.{u}) :
    HasFiniteColimits (FiniteEtale X) :=
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

end AlgebraicGeometry.Scheme
