module

public import Mathlib.Topology.Specialization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Composition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedPoints.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeConditions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.WeaklyAssociatedPoints.Relative.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Impurity.Henselization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FiniteType

/-!
# Purity of modules along a fibre of a morphism of algebraic spaces

A finite type quasi-coherent module on a finite type decent morphism of algebraic
spaces is pure above a point of the base when it admits no scheme-valued impurity
that is quasi-finite at the special point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FiniteType

/-- Quasi-finiteness at a point is preserved by composition. -/
theorem QuasiFiniteAt.comp {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : Points X)
    (hf : FiniteType.QuasiFiniteAt f x)
    (hg : FiniteType.QuasiFiniteAt g (Points.map f x)) :
    FiniteType.QuasiFiniteAt (f ≫ g) x := by
  obtain ⟨U, i, hi, ⟨u, hu⟩, hif, hifq⟩ := hf
  obtain ⟨V, j, hj, ⟨v, hv⟩, hjg, hjgq⟩ := hg
  letI := hi
  letI := hj
  letI := hif
  letI := hifq
  letI := hjg
  letI := hjgq
  let a := Limits.pullback.fst (i ≫ f) j
  let b := Limits.pullback.snd (i ≫ f) j
  letI : IsOpenImmersion a :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (i ≫ f) j).flip hj
  letI : LocallyOfFiniteType b := inferInstance
  letI : LocallyQuasiFinite b := inferInstance
  obtain ⟨z, hza, _⟩ := Points.exists_of_map_eq
    (IsPullback.of_hasPullback (i ≫ f) j) u v (by simp [hu, hv])
  have w : (a ≫ i) ≫ (f ≫ g) = b ≫ (j ≫ g) := by
    calc
      (a ≫ i) ≫ (f ≫ g) = (a ≫ (i ≫ f)) ≫ g := by simp only [Category.assoc]
      _ = (b ≫ j) ≫ g := congrArg (fun k => k ≫ g) Limits.pullback.condition
      _ = b ≫ (j ≫ g) := Category.assoc _ _ _
  obtain ⟨hft, hq⟩ := locallyQuasiFinite_comp b (j ≫ g)
  refine ⟨_, a ≫ i, inferInstance, ⟨z, ?_⟩, ?_, ?_⟩
  · rw [Points.map_comp]
    exact (congrArg (Points.map i) hza).trans hu
  · exact w.symm ▸ hft
  · exact w.symm ▸ hq

end AlgebraicGeometry.AlgebraicSpace.FiniteType

namespace AlgebraicGeometry.AlgebraicSpace.Modules

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic module sheaves have the same weakly associated points. -/
theorem weakAss_eq_of_iso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {F G : X.Modules} (e : F ≅ G) : F.weakAss = G.weakAss := by
  ext x
  change etaleStalkWeakAss F x ↔ etaleStalkWeakAss G x
  have he (xbar : GeometricPoint X) :
      Ideal.IsWeaklyAssociatedToModule (etaleLocalRing X xbar) (stalkModuleCat xbar F)
          (IsLocalRing.maximalIdeal (etaleLocalRing X xbar)) ↔
        Ideal.IsWeaklyAssociatedToModule (etaleLocalRing X xbar) (stalkModuleCat xbar G)
          (IsLocalRing.maximalIdeal (etaleLocalRing X xbar)) := by
    let e' : stalkModuleCat xbar F ≅ stalkModuleCat xbar G :=
      ((GeometricPoint.toSmallEtalePoint xbar).sheafModuleStalkFunctor
      (structureSheaf X)).mapIso e
    change _ ∈ weaklyAssociatedPrimes _ _ ↔ _ ∈ weaklyAssociatedPrimes _ _
    rw [e'.toLinearEquiv.weaklyAssociatedPrimes_eq]
  constructor
  · intro h xbar hx
    exact (he xbar).mp (h xbar hx)
  · intro h xbar hx
    exact (he xbar).mpr (h xbar hx)

/-- The relative assassin is invariant under isomorphism of module sheaves. -/
theorem relativeAssassin_eq_of_iso {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {F G : X.Modules} (e : F ≅ G) :
    relativeAssassin f F = relativeAssassin f G := by
  ext x
  simp only [mem_relativeAssassin_iff,
    weakAss_eq_of_iso ((pullback (fieldFiberι f _)).mapIso e)]

/-- Relative associated points correspond under an isomorphism over the base. -/
private theorem relativeAssassin_mem_pullback_iff_of_iso {S : Scheme.{u}}
    {X X' Y : AlgebraicSpace S} {f : X ⟶ Y} [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] (e : X' ≅ X) (f' : X' ⟶ Y)
    (w : e.hom ≫ f = f') (x' : Points X') :
    x' ∈ relativeAssassin f' ((pullback e.hom).obj F) ↔
      Points.map e.hom x' ∈ relativeAssassin f F := by
  have sq : IsPullback e.hom f' f (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨by simpa using w⟩
  constructor
  · exact relativeAssassin.mem_map_of_mem F sq
  · intro hx
    obtain ⟨z, hz, he, _⟩ := relativeAssassin.exists_of_mem_map_eq F sq
      (y' := Points.map f' x') hx
      (by simp [← Points.map_comp, w])
    have hz' : z = x' := by
      have := congrArg (Points.map e.inv) he
      simpa [← Points.map_comp] using this
    exact hz' ▸ hz

/-- The canonical identification of iterated base changes preserves relative associated points. -/
private theorem relativeAssassin_mem_iteratedPullback_iff {S : Scheme.{u}} {X Y Y' T : AlgebraicSpace S}
    (f : X ⟶ Y) [FiniteType f] (F : X.Modules) [F.IsQuasicoherent]
    (g : Y' ⟶ Y) (h : T ⟶ Y')
    (ξ : Points (Limits.pullback (Limits.pullback.snd f g) h)) :
    ξ ∈ relativeAssassin (Limits.pullback.snd (Limits.pullback.snd f g) h)
        ((pullback (Limits.pullback.fst (Limits.pullback.snd f g) h)).obj
          ((pullback (Limits.pullback.fst f g)).obj F)) ↔
      Points.map (Limits.pullbackLeftPullbackSndIso f g h).hom ξ ∈
        relativeAssassin (Limits.pullback.snd f (h ≫ g))
          ((pullback (Limits.pullback.fst f (h ≫ g))).obj F) := by
  let e := Limits.pullbackLeftPullbackSndIso f g h
  let a := Limits.pullback.fst (Limits.pullback.snd f g) h
  let b := Limits.pullback.fst f g
  let c := Limits.pullback.fst f (h ≫ g)
  have w : e.hom ≫ c = a ≫ b := Limits.pullbackLeftPullbackSndIso_hom_fst f g h
  let em : (pullback a).obj ((pullback b).obj F) ≅
      (pullback e.hom).obj ((pullback c).obj F) :=
    (pullbackCompIso a b).app F ≪≫
      eqToIso (congrArg (fun k => (pullback k).obj F) w.symm) ≪≫
      ((pullbackCompIso e.hom c).app F).symm
  rw [relativeAssassin_eq_of_iso _ em]
  exact relativeAssassin_mem_pullback_iff_of_iso _ e _
    (Limits.pullbackLeftPullbackSndIso_hom_snd f g h) ξ

/-- A finite type quasi-coherent module on a finite type decent morphism of
algebraic spaces is pure above a point of the base when it admits no
scheme-valued impurity that is quasi-finite at the special point. -/
def IsPureAlong {S : Scheme.{u}} {X Y : AlgebraicSpace S} (F : X.Modules)
    (f : X ⟶ Y) [FiniteType f] [Decent f] [F.IsQuasicoherent] [F.IsFiniteType]
    (y : |Y|) : Prop :=
  ∀ (T : Over S) (h : ofOver T ⟶ Y) (t' t : T.left)
      (ξ : Points (Limits.pullback f h)),
    ¬ (Specializes t' t ∧
        Points.map h (ofOver.pointsEquiv T t) = y ∧
        Points.map (Limits.pullback.snd f h) ξ = ofOver.pointsEquiv T t' ∧
        FiniteType.QuasiFiniteAt h (ofOver.pointsEquiv T t) ∧
        ξ ∈ relativeAssassin (Limits.pullback.snd f h)
          ((pullback (Limits.pullback.fst f h)).obj F) ∧
        ofOver.pointsEquiv T t ∉
          Points.map (Limits.pullback.snd f h) '' closure {ξ})

/-- Purity above a point of the base is the absence of scheme-valued impurities
that are quasi-finite at the special point. -/
theorem isPureAlong_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] (y : |Y|) :
    IsPureAlong F f y ↔
      ∀ (T : Over S) (h : ofOver T ⟶ Y) (t' t : T.left)
          (ξ : Points (Limits.pullback f h)),
        ¬ (Specializes t' t ∧
            Points.map h (ofOver.pointsEquiv T t) = y ∧
            Points.map (Limits.pullback.snd f h) ξ = ofOver.pointsEquiv T t' ∧
            FiniteType.QuasiFiniteAt h (ofOver.pointsEquiv T t) ∧
            ξ ∈ relativeAssassin (Limits.pullback.snd f h)
              ((pullback (Limits.pullback.fst f h)).obj F) ∧
            ofOver.pointsEquiv T t ∉
              Points.map (Limits.pullback.snd f h) '' closure {ξ}) :=
  Iff.rfl

namespace IsPureAlong

/-- Purity of a finite-type quasi-coherent module above a point is preserved
by a pointed base change that is quasi-finite at the source point. -/
theorem pullback_of_quasiFiniteAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [FiniteType f] [Decent f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (y : |Y|) {Y' : AlgebraicSpace S}
    (g : Y' ⟶ Y) (y' : |Y'|) (hpoint : Points.map g y' = y)
    (hquasi : FiniteType.QuasiFiniteAt g y') (hpure : IsPureAlong F f y) :
    IsPureAlong ((pullback (Limits.pullback.fst f g)).obj F)
      (Limits.pullback.snd f g) y' := by
  intro T h t' t ξ hbad
  obtain ⟨hs, ht, hξ, hq, hAss, hnot⟩ := hbad
  let e := Limits.pullbackLeftPullbackSndIso f g h
  apply hpure T (h ≫ g) t' t (Points.map e.hom ξ)
  refine ⟨hs, by simp [ht, hpoint], ?_, ?_,
    (relativeAssassin_mem_iteratedPullback_iff f F g h ξ).mp hAss, ?_⟩
  · simpa [← Points.map_comp, e] using hξ
  · exact FiniteType.QuasiFiniteAt.comp h g _ hq (ht.symm ▸ hquasi)
  · rintro ⟨θ, hθ, hθt⟩
    have hspecial : Specializes ξ (Points.map e.inv θ) := by
      simpa [← Points.map_comp] using
        (specializes_iff_mem_closure.mpr hθ).map (Points.continuous_map e.inv)
    apply hnot
    refine ⟨Points.map e.inv θ, specializes_iff_mem_closure.mp hspecial, ?_⟩
    simpa [← Points.map_comp, e] using hθt


end IsPureAlong

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Purity above `y` is equivalent to the non-existence of an impurity that is quasi-finite
at the special point. -/
theorem isPureAlong_iff_not_exists_quasiFiniteAt (F : X.Modules) (f : X ⟶ Y)
    [FiniteType f] [Decent f] [F.IsQuasicoherent] [F.IsFiniteType] (y : Points Y) :
    F.IsPureAlong f y ↔ ¬ Impurity.exists_quasiFiniteAt F f y := by
  constructor
  · intro hpure ⟨I, hI⟩
    apply hpure I.T I.g I.genericPoint I.specialPoint I.point
    refine ⟨I.specializes, I.map_specialPoint, I.map_point, hI,
      I.mem_relativeAssassin, ?_⟩
    rintro ⟨θ, hθ, hEq⟩
    exact Set.disjoint_left.1 I.closure_disjoint_fiber hθ hEq
  · intro hpure T h t' t ξ ⟨hs, hy, hξ, hq, hAss, hnot⟩
    apply hpure
    exact ⟨Impurity.of T h t' t hs hy ξ hξ hAss
      (Set.disjoint_left.2 fun θ hθ hEq => hnot ⟨θ, hθ, hEq⟩), hq⟩

/-- Purity above `y` is equivalent to the non-existence of an étale-neighbourhood impurity. -/
theorem isPureAlong_iff_not_exists_etaleNeighbourhood (F : X.Modules) (f : X ⟶ Y)
    [FiniteType f] [Decent f] [F.IsQuasicoherent] [F.IsFiniteType] (y : Points Y) :
    F.IsPureAlong f y ↔ ¬ Impurity.exists_etaleNeighbourhood F f y := by
  exact (isPureAlong_iff_not_exists_quasiFiniteAt F f y).trans
    (not_congr (Impurity.exists_etaleNeighbourhood_iff_exists_quasiFiniteAt F f y)).symm

/-- Purity above `y` is equivalent to the non-existence of an impurity over a strict
henselization at a geometric point lying over `y`. -/
theorem isPureAlong_iff_not_exists_strictHenselization (F : X.Modules) (f : X ⟶ Y)
    [FiniteType f] [Decent f] [F.IsQuasicoherent] [F.IsFiniteType] (y : Points Y)
    (ybar : GeometricPoint Y) (hy : ybar.liesOver y) :
    F.IsPureAlong f y ↔ ¬ Impurity.exists_strictHenselization F f y ybar := by
  exact (isPureAlong_iff_not_exists_etaleNeighbourhood F f y).trans
    (not_congr
      (Impurity.exists_strictHenselization_iff_exists_etaleNeighbourhood F f y ybar hy)).symm

/-- A finite type quasi-coherent module is universally pure above `y` when it has no
scheme-valued impurity above `y`. -/
def IsUniversallyPureAlong (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] (y : Points Y) : Prop :=
  ∀ {T : Over S} (g : ofOver T ⟶ Y) (t' t : T.left)
    (ξ : Points (Limits.pullback f g)),
    Specializes t' t →
      Points.map g (ofOver.pointsEquiv T t) = y →
        ξ ∈ relativeAssassin (Limits.pullback.snd f g)
            ((pullback (Limits.pullback.fst f g)).obj F) →
          Points.map (Limits.pullback.snd f g) ξ = ofOver.pointsEquiv T t' →
            ∃ θ : Points (Limits.pullback f g),
              Specializes ξ θ ∧
                Points.map (Limits.pullback.snd f g) θ = ofOver.pointsEquiv T t

/-- Universal purity above `y` is the absence of every scheme-valued impurity of `F`
above `y`. -/
theorem isUniversallyPureAlong_iff (F : X.Modules) (f : X ⟶ Y)
    [FiniteType f] [Decent f] [F.IsQuasicoherent] [F.IsFiniteType] (y : Points Y) :
    F.IsUniversallyPureAlong f y ↔
      ∀ {T : Over S} (g : ofOver T ⟶ Y) (t' t : T.left)
        (ξ : Points (Limits.pullback f g)),
        Specializes t' t →
          Points.map g (ofOver.pointsEquiv T t) = y →
            ξ ∈ relativeAssassin (Limits.pullback.snd f g)
                ((pullback (Limits.pullback.fst f g)).obj F) →
              Points.map (Limits.pullback.snd f g) ξ = ofOver.pointsEquiv T t' →
                ∃ θ : Points (Limits.pullback f g),
                  Specializes ξ θ ∧
                    Points.map (Limits.pullback.snd f g) θ =
                      ofOver.pointsEquiv T t :=
  Iff.rfl

/-- A finite type quasi-coherent module is pure relative to `Y` when it is pure above
every point of `Y`. -/
def IsPureOver (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] : Prop :=
  ∀ y : Points Y, F.IsPureAlong f y

/-- Relative purity is purity above every point of the base. -/
theorem isPureOver_iff (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] :
    F.IsPureOver f ↔ ∀ y : Points Y, F.IsPureAlong f y :=
  Iff.rfl

/-- A finite type quasi-coherent module is universally pure relative to `Y` when it is
universally pure above every point of `Y`. -/
def IsUniversallyPureOver (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] : Prop :=
  ∀ y : Points Y, F.IsUniversallyPureAlong f y

/-- Universal relative purity is universal purity above every point of the base. -/
theorem isUniversallyPureOver_iff (F : X.Modules) (f : X ⟶ Y)
    [FiniteType f] [Decent f] [F.IsQuasicoherent] [F.IsFiniteType] :
    F.IsUniversallyPureOver f ↔ ∀ y : Points Y, F.IsUniversallyPureAlong f y :=
  Iff.rfl

namespace IsUniversallyPureAlong

/-- A finite type quasi-coherent module on a finite type decent morphism of algebraic
spaces is universally pure above a point if and only if its pullback along every
pointed base change is pure above the selected point. -/
theorem iff_forall_pointedBaseChange {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] (y : Points Y) :
    F.IsUniversallyPureAlong f y ↔
      ∀ {Y' : AlgebraicSpace S} (g : Y' ⟶ Y) (y' : Points Y'),
        Points.map g y' = y →
          ((Modules.pullback (Limits.pullback.fst f g)).obj F).IsPureAlong
            (Limits.pullback.snd f g) y' := by
  constructor
  · intro hpure Y' g y' hy T h t' t ξ hbad
    obtain ⟨hs, ht, hξ, _, hAss, hnot⟩ := hbad
    let e := Limits.pullbackLeftPullbackSndIso f g h
    have hξ' : Points.map (Limits.pullback.snd f (h ≫ g)) (Points.map e.hom ξ) =
        ofOver.pointsEquiv T t' := by
      simpa [← Points.map_comp, e] using hξ
    obtain ⟨θ, hθ, hθt⟩ := hpure (h ≫ g) t' t (Points.map e.hom ξ) hs
      (by simp [ht, hy]) ((relativeAssassin_mem_iteratedPullback_iff f F g h ξ).mp hAss) hξ'
    have hspecial : Specializes ξ (Points.map e.inv θ) := by
      simpa [← Points.map_comp] using hθ.map (Points.continuous_map e.inv)
    apply hnot
    refine ⟨Points.map e.inv θ, specializes_iff_mem_closure.mp hspecial, ?_⟩
    simpa [← Points.map_comp, e] using hθt
  · intro hpure T g t' t ξ hs ht hAss hξ
    let p := Limits.pullback.snd f g
    let M := (pullback (Limits.pullback.fst f g)).obj F
    let e := asIso (Limits.pullback.fst p (𝟙 (ofOver T)))
    let ξ' := Points.map e.inv ξ
    have w : e.hom ≫ p = Limits.pullback.snd p (𝟙 (ofOver T)) := by
      simpa [e] using (Limits.pullback.condition (f := p) (g := 𝟙 (ofOver T)))
    have hAss' : ξ' ∈ relativeAssassin (Limits.pullback.snd p (𝟙 (ofOver T)))
        ((pullback e.hom).obj M) :=
      (relativeAssassin_mem_pullback_iff_of_iso M e _ w ξ').mpr
        (by simpa [ξ', ← Points.map_comp] using hAss)
    have hξ' : Points.map (Limits.pullback.snd p (𝟙 (ofOver T))) ξ' =
        ofOver.pointsEquiv T t' := by
      simpa [← w, ξ', ← Points.map_comp] using hξ
    by_contra hnone
    apply hpure g (ofOver.pointsEquiv T t) ht T (𝟙 (ofOver T)) t' t ξ'
    refine ⟨hs, by simp, hξ', FiniteType.quasiFiniteAt_of_locallyQuasiFinite _ _,
      hAss', ?_⟩
    rintro ⟨θ', hθ', hθt'⟩
    apply hnone
    refine ⟨Points.map e.hom θ', ?_, ?_⟩
    · simpa [ξ', ← Points.map_comp] using
        (specializes_iff_mem_closure.mpr hθ').map (Points.continuous_map e.hom)
    · change Points.map p (Points.map e.hom θ') = ofOver.pointsEquiv T t
      rw [← Points.map_comp, w]
      exact hθt'

end IsUniversallyPureAlong

namespace IsUniversallyPureOver

/-- A finite type quasi-coherent module on a finite type decent morphism of algebraic
spaces is universally pure relative to its base if and only if every base change
is pure relative to the new base. -/
theorem iff_forall_baseChange {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (F : X.Modules) (f : X ⟶ Y) [FiniteType f] [Decent f]
    [F.IsQuasicoherent] [F.IsFiniteType] :
    F.IsUniversallyPureOver f ↔
      ∀ {Y' : AlgebraicSpace S} (g : Y' ⟶ Y),
        ((Modules.pullback (Limits.pullback.fst f g)).obj F).IsPureOver
          (Limits.pullback.snd f g) := by
  constructor
  · intro h Y' g y'
    exact (IsUniversallyPureAlong.iff_forall_pointedBaseChange F f
      (Points.map g y')).mp (h (Points.map g y')) g y' rfl
  · intro h y
    apply (IsUniversallyPureAlong.iff_forall_pointedBaseChange F f y).mpr
    intro Y' g y' _
    exact h g y'

end IsUniversallyPureOver
end AlgebraicGeometry.AlgebraicSpace.Modules

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- An algebraic space is pure above `y` when its structure sheaf is pure above `y`. -/
def IsPureAlong (f : X ⟶ Y) [FiniteType f] [Decent f] (y : Points Y) : Prop :=
  Modules.IsPureAlong (SheafOfModules.unit (structureSheaf X) : X.Modules) f y

/-- Purity of an algebraic space above `y` is module purity of its structure sheaf. -/
theorem isPureAlong_iff_structureSheaf (f : X ⟶ Y) [FiniteType f] [Decent f]
    (y : Points Y) :
    IsPureAlong f y ↔
      Modules.IsPureAlong (SheafOfModules.unit (structureSheaf X) : X.Modules) f y :=
  Iff.rfl

/-- An algebraic space is pure relative to `Y` when its structure sheaf is pure relative
to `Y`. -/
def IsPureOver (f : X ⟶ Y) [FiniteType f] [Decent f] : Prop :=
  Modules.IsPureOver (SheafOfModules.unit (structureSheaf X) : X.Modules) f

/-- Relative purity of an algebraic space is relative module purity of its structure sheaf. -/
theorem isPureOver_iff_structureSheaf (f : X ⟶ Y) [FiniteType f] [Decent f] :
    IsPureOver f ↔
      Modules.IsPureOver (SheafOfModules.unit (structureSheaf X) : X.Modules) f :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace
