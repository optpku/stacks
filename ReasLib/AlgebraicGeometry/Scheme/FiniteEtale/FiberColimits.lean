module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finite colimits of geometric fibres

Disjoint-union branches are read through the native scheme coproduct. Quotient
surjectivity is proved using integral lying-over and separably-closed étale
lifting. Descent uses the inverse of the canonical bijection from the quotient
of the geometric fibre; no prime or geometric representative is chosen as data.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
variable (point : Spec (.of K) ⟶ X)

namespace FiberColimits

section Coproduct

variable {ι : Type u} [Finite ι] (Y : ι → FiniteEtale X)

/-- Read the actual disjoint-union branch of a geometric point. -/
def branch (t : (fiber point).obj (coproduct Y)) : ι :=
  ((AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).symm (t.left (default : Spec (.of K)))).1

/-- The one-point source lies in the branch determined by its underlying point. -/
theorem branch_range (t : (fiber point).obj (coproduct Y)) :
    Set.range t.left ⊆ Set.range (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) := by
  rintro x ⟨z, rfl⟩
  change Spec (.of K) at z
  have hz : z = (default : Spec (.of K)) := Subsingleton.elim _ _
  subst z
  let p := (AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).symm (t.left (default : Spec (.of K)))
  exact ⟨p.2, by
    change Sigma.ι (fun i ↦ (Y i).left) p.1 p.2 = t.left (default : Spec (.of K))
    rw [← AlgebraicGeometry.sigmaMk_mk]
    exact (AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).apply_symm_apply _⟩

/-- The branch point uses the native inverse of the coproduct open immersion. -/
def branchPoint (t : (fiber point).obj (coproduct Y)) :
    (fiber point).obj (Y (branch point Y t)) := by
  letI : IsOpenImmersion (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) :=
    inferInstanceAs (IsOpenImmersion ((AlgebraicGeometry.sigmaOpenCover (fun i ↦ (Y i).left)).f _))
  exact Over.homMk
    (IsOpenImmersion.lift
      (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) t.left (branch_range point Y t))
    (w := by
      change IsOpenImmersion.lift
        (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) t.left
          (branch_range point Y t) ≫ (Y (branch point Y t)).hom = point
      have hfac := IsOpenImmersion.lift_fac
        (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) t.left
          (branch_range point Y t)
      have h : IsOpenImmersion.lift
          (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) t.left
            (branch_range point Y t) ≫ (Y (branch point Y t)).hom =
          t.left ≫ Sigma.desc (fun i ↦ (Y i).hom) := by
        simpa only [Category.assoc, Sigma.ι_desc] using
          congrArg (fun f ↦ f ≫ Sigma.desc (fun i ↦ (Y i).hom)) hfac
      exact h.trans (Over.w t))

/-- Reinserting the lifted branch point recovers the original geometric point. -/
theorem branchPoint_fac (t : (fiber point).obj (coproduct Y)) :
    (finiteFiber point).map (FiniteEtale.coproductι Y (branch point Y t))
      (branchPoint point Y t) = t := by
  apply Over.OverMorphism.ext
  change IsOpenImmersion.lift
    (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) t.left
      (branch_range point Y t) ≫
    Sigma.ι (fun i ↦ (Y i).left) (branch point Y t) = t.left
  exact IsOpenImmersion.lift_fac _ _ _

/-- The coproduct branch of an included point is its given index. -/
theorem branch_ι (i : ι) (s : (fiber point).obj (Y i)) :
    branch point Y ((finiteFiber point).map (FiniteEtale.coproductι Y i) s) = i := by
  change ((AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).symm
    (Sigma.ι (fun i ↦ (Y i).left) i (s.left (default : Spec (.of K))))).1 = i
  rw [← AlgebraicGeometry.sigmaMk_mk]
  simp only [Homeomorph.symm_apply_apply]

/-- A cocone of finite-set maps is evaluated on the actual branch point. -/
def coproductDesc (c : Cocone (Discrete.functor Y ⋙ finiteFiber point)) :
    (finiteFiber point).obj (coproduct Y) ⟶ c.pt :=
  FintypeCat.homMk fun t ↦ c.ι.app ⟨branch point Y t⟩ (branchPoint point Y t)

/-- Branch evaluation factors every leg of the mapped coproduct cocone. -/
theorem coproductDesc_fac (c : Cocone (Discrete.functor Y ⋙ finiteFiber point))
    (i : ι) :
    (finiteFiber point).map (FiniteEtale.coproductι Y i) ≫ coproductDesc point Y c =
      c.ι.app ⟨i⟩ := by
  apply FintypeCat.hom_ext
  intro s
  change c.ι.app
      ⟨branch point Y ((finiteFiber point).map (FiniteEtale.coproductι Y i) s)⟩
      (branchPoint point Y ((finiteFiber point).map (FiniteEtale.coproductι Y i) s)) =
    c.ι.app ⟨i⟩ s
  have hb := branch_ι point Y i s
  generalize ht : (finiteFiber point).map (FiniteEtale.coproductι Y i) s = t at *
  subst i
  change c.ι.app ⟨branch point Y t⟩ (branchPoint point Y t) =
    c.ι.app ⟨branch point Y t⟩ s
  congr 1
  apply Over.OverMorphism.ext
  apply (cancel_mono (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t))).1
  have hfac := congrArg (fun f ↦ f.left) (branchPoint_fac point Y t)
  have hs := congrArg (fun f ↦ f.left) ht
  exact hfac.trans hs.symm

/-- The preserved coproduct has an explicit descent function. -/
def coproductIsColimit :
    IsColimit ((finiteFiber point).mapCocone (FiniteEtale.coproductCofan Y)) where
  desc := coproductDesc point Y
  fac := by
    rintro c ⟨i⟩
    exact coproductDesc_fac point Y c i
  uniq := by
    intro c m hm
    apply FintypeCat.hom_ext
    intro t
    have h := ConcreteCategory.congr_hom (hm ⟨branch point Y t⟩)
      (branchPoint point Y t)
    change m ((finiteFiber point).map
      (FiniteEtale.coproductι Y (branch point Y t)) (branchPoint point Y t)) = _ at h
    rw [branchPoint_fac] at h
    exact h

end Coproduct

namespace Coequalizer

variable {Z Y : FiniteEtale X} (a b : Z ⟶ Y)

/-- The equalizer inclusion is injective on its literal subring carrier. -/
theorem inclusion_injective (U : X.Opens) :
    Function.Injective (FiniteEtale.Coequalizer.inclusion a b U).hom := by
  intro x y h
  exact Subtype.ext h

/-- Finite coordinates over the base are integral over the intermediate equalizer ring. -/
theorem inclusion_integral (U : X.affineOpens) :
    (FiniteEtale.Coequalizer.inclusion a b U).hom.IsIntegral := by
  letI : IsFinite Y.hom := Y.prop.1
  have h := (FiniteEtale.Coequalizer.structureMap Y U).finite_appTop.to_isIntegral
  intro x
  apply RingHom.IsIntegralElem.of_comp
    (f := (FiniteEtale.Coequalizer.algebra a b U).hom.hom)
  exact h x

/-- Select a base affine chart by its actual cover-index operation. -/
def affineIndex : X.affineOpens :=
  X.directedAffineCover.idx (point default)

/-- The quotient point lies in the chosen native gluing chart. -/
theorem chart_range (t : (fiber point).obj (FiniteEtale.Coequalizer.obj a b)) :
    Set.range t.left ⊆ Set.range
      (colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor (affineIndex point)) := by
  rintro _ ⟨x, rfl⟩
  rw [← (FiniteEtale.Coequalizer.gluingData a b).preimage_toBase_eq_range_ι]
  change (t.left ≫ FiniteEtale.Coequalizer.toBase a b) x ∈
    Set.range (X.directedAffineCover.f (affineIndex point))
  have hw : t.left ≫ FiniteEtale.Coequalizer.toBase a b = point := Over.w t
  rw [hw]
  change Spec (.of K) at x
  have hx : x = (default : Spec (.of K)) := Subsingleton.elim _ _
  rw [hx]
  exact X.directedAffineCover.covers (point default)

/-- Restrict the actual quotient point to the affine equalizer spectrum. -/
def affinePoint (t : (fiber point).obj (FiniteEtale.Coequalizer.obj a b)) :
    Spec (.of K) ⟶ Spec (FiniteEtale.Coequalizer.ring a b (affineIndex point)) := by
  letI : IsOpenImmersion (colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor
      (affineIndex point)) :=
    inferInstanceAs (IsOpenImmersion (((FiniteEtale.Coequalizer.gluingData a b).cover).f _))
  exact IsOpenImmersion.lift
    (colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor (affineIndex point))
    t.left (chart_range point a b t)

/-- Lying-over supplies a prime, without choosing a section of the spectrum map.
Such a prime need not be unique (already for the diagonal `K → K × K`). -/
theorem exists_sectionPrime (t : (fiber point).obj (FiniteEtale.Coequalizer.obj a b)) :
    ∃ p : PrimeSpectrum (FiniteEtale.Coequalizer.sectionRing Y (affineIndex point)),
      PrimeSpectrum.comap (FiniteEtale.Coequalizer.inclusion a b (affineIndex point)).hom p =
        (affinePoint point a b t) default :=
  (inclusion_integral a b (affineIndex point)).comap_surjective
    (inclusion_injective a b (affineIndex point)) ((affinePoint point a b t) default)

/-- A supplied affine prime gives its actual point in the finite étale source. -/
def sourcePoint (p : PrimeSpectrum
    (FiniteEtale.Coequalizer.sectionRing Y (affineIndex point))) : Y.left :=
  (FiniteEtale.Coequalizer.preimage Y (affineIndex point)).ι
    ((FiniteEtale.Coequalizer.preimage Y (affineIndex point)).toScheme.isoSpec.inv
      p)

/-- Affine coordinate compatibility places the lifted point over the original point. -/
theorem sourcePoint_fac (t : (fiber point).obj (FiniteEtale.Coequalizer.obj a b))
    (p : PrimeSpectrum (FiniteEtale.Coequalizer.sectionRing Y (affineIndex point)))
    (hp : PrimeSpectrum.comap
      (FiniteEtale.Coequalizer.inclusion a b (affineIndex point)).hom p =
        (affinePoint point a b t) default) :
    (FiniteEtale.Coequalizer.π a b).left (sourcePoint point (Y := Y) p) = t.left (default : Spec (.of K)) := by
  let U := affineIndex point
  have hchart :
      (FiniteEtale.Coequalizer.preimage Y U).ι ≫ (FiniteEtale.Coequalizer.π a b).left =
        (FiniteEtale.Coequalizer.preimage Y U).toScheme.toSpecΓ ≫
          Spec.map (FiniteEtale.Coequalizer.inclusion a b U) ≫
            colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor U := by
    apply (cancel_epi (pullbackRestrictIsoRestrict Y.hom (U : X.Opens)).hom).1
    rw [← Category.assoc, pullbackRestrictIsoRestrict_hom_ι]
    change (X.directedAffineCover.pullback₁ Y.hom).f U ≫
      FiniteEtale.Coequalizer.quotient a b = _
    dsimp only [FiniteEtale.Coequalizer.quotient]
    rw [Scheme.Cover.ι_glueMorphisms]
    rfl
  calc
    (FiniteEtale.Coequalizer.π a b).left (sourcePoint point (Y := Y) p) =
        (colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor U)
          (Spec.map (FiniteEtale.Coequalizer.inclusion a b U)
            p) := by
      change ((FiniteEtale.Coequalizer.preimage Y U).toScheme.isoSpec.inv ≫
        (FiniteEtale.Coequalizer.preimage Y U).ι ≫
          (FiniteEtale.Coequalizer.π a b).left) p = _
      rw [hchart, ← Category.assoc, ← Category.assoc, Scheme.isoSpec_inv_toSpecΓ]
      rfl
    _ = (colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor U)
        ((affinePoint point a b t) (default : Spec (.of K))) :=
      congrArg _ hp
    _ = t.left (default : Spec (.of K)) := by
      exact congrArg (fun f : Spec (.of K) ⟶ _ ↦ f (default : Spec (.of K)))
        (IsOpenImmersion.lift_fac _ _ (chart_range point a b t))

/-- Morphisms between finite étale schemes are étale. -/
theorem quotient_etale : Etale (FiniteEtale.Coequalizer.π a b).left := by
  letI : Etale (FiniteEtale.Coequalizer.obj a b).hom :=
    (FiniteEtale.Coequalizer.obj a b).prop.2
  letI : Etale ((FiniteEtale.Coequalizer.π a b).left ≫
      (FiniteEtale.Coequalizer.obj a b).hom) := by
    rw [MorphismProperty.Over.w]
    exact Y.prop.2
  exact Etale.of_comp (f := (FiniteEtale.Coequalizer.π a b).left)
    (FiniteEtale.Coequalizer.obj a b).hom

/-- Every quotient-fibre point has a preimage. Lying-over and étale lifting
are used only in this proposition, not to define a representative function. -/
theorem fiber_π_surjective :
    Function.Surjective ((finiteFiber point).map (FiniteEtale.Coequalizer.π a b)) := by
  intro t
  obtain ⟨p, hp⟩ := exists_sectionPrime point a b t
  letI := quotient_etale a b
  obtain ⟨l, hl, _⟩ :=
    Scheme.exists_fac_of_etale_of_isSepClosed (FiniteEtale.Coequalizer.π a b).left
      t.left (sourcePoint point (Y := Y) p) (sourcePoint_fac point a b t p hp)
  refine ⟨Over.homMk l (w := ?_), Over.OverMorphism.ext hl⟩
  calc
    l ≫ Y.hom = l ≫ (FiniteEtale.Coequalizer.π a b).left ≫
        (FiniteEtale.Coequalizer.obj a b).hom := by rw [MorphismProperty.Over.w]
    _ = t.left ≫ (FiniteEtale.Coequalizer.obj a b).hom := by
      rw [← Category.assoc, hl]
    _ = point := Over.w t

omit [IsAlgClosed K] in
/-- A geometric point in a split finite cover lies on a frame branch. -/
theorem exists_geometric_branch {S : Scheme.{u}} (Y : X.FiniteEtale)
    (n : ℕ) (v : S ⟶ (GeometricFrames.frameOpen Y n).toScheme)
    (g : S ⟶ X) (hv : v ≫ GeometricFrames.frameMap Y n = g)
    (s : Spec (.of K) ⟶ S) (y : Spec (.of K) ⟶ Y.left)
    (hy : y ≫ Y.hom = s ≫ g) :
    ∃ j : ULift.{u} (Fin n),
      s ≫ FrameSplitting.overSection Y n v g hv j ≫ pullback.fst Y.hom g = y := by
  let l : Spec (.of K) ⟶ pullback Y.hom g := pullback.lift y s hy
  obtain ⟨j, t, ht⟩ := (FrameSplitting.overCover Y n v g hv).exists_eq (l default)
  have hrange : Set.range l ⊆ Set.range (FrameSplitting.overSection Y n v g hv j) := by
    rintro _ ⟨w, rfl⟩
    obtain rfl := Subsingleton.elim w (default : Spec (.of K))
    exact ⟨t, ht⟩
  let z := IsOpenImmersion.lift (FrameSplitting.overSection Y n v g hv j) l hrange
  have hz : z ≫ FrameSplitting.overSection Y n v g hv j = l :=
    IsOpenImmersion.lift_fac _ _ hrange
  have hzs : z = s := by
    have h := hz =≫ pullback.snd Y.hom g
    simpa only [Category.assoc, FrameSplitting.overSection_snd, Category.comp_id,
      l, pullback.lift_snd] using h
  refine ⟨j, ?_⟩
  have h := hz =≫ pullback.fst Y.hom g
  simpa only [hzs, Category.assoc, l, pullback.lift_fst] using h

/-- Evaluations into a nonzero ring distinguish function indices. -/
theorem function_index_eq {Q R L : Type u} [CommRing R] [CommRing L]
    (φ : R →+* L) (h01 : (1 : L) ≠ 0) (q q' : Q)
    (h : ∀ f : Q → R, φ (f q) = φ (f q')) : q = q' := by
  classical
  by_contra hne
  have he := h (fun t ↦ if t = q then 1 else 0)
  apply h01
  simpa [Ne.symm hne] using he

/-- Transporting evaluation along a ring isomorphism still distinguishes indices. -/
theorem function_index_eq_of_iso {A R L : CommRingCat.{u}} {Q : Type u}
    (e : A ≅ CommRingCat.of (Q → R)) (φ : R ⟶ L) (h01 : (1 : L) ≠ 0)
    (q q' : Q)
    (h : e.hom ≫ CommRingCat.ofHom (Pi.evalRingHom _ q) ≫ φ =
      e.hom ≫ CommRingCat.ofHom (Pi.evalRingHom _ q') ≫ φ) : q = q' := by
  apply function_index_eq φ.hom h01
  intro f
  have he := ConcreteCategory.congr_hom h (e.inv f)
  have hi : e.hom (e.inv f) = f := ConcreteCategory.congr_hom e.inv_hom_id f
  change φ (e.hom (e.inv f) q) = φ (e.hom (e.inv f) q') at he
  rwa [hi] at he

/-- The split affine equalizer separates distinct geometric relation classes. -/
theorem generated_of_equalizer_evaluations [IsAffine X]
    (point : Spec (.of K) ⟶ X) {Z Y : X.FiniteEtale} (a b : Z ⟶ Y)
    (u v : (finiteFiber point).obj Y)
    (h : ∀ r : (CommRingCat.Under.equalizerFork
        (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt.right,
      u.left.appTop ((CommRingCat.Under.equalizerFork
        (PullbackSections.originalMap a) (PullbackSections.originalMap b)).ι.right r) =
      v.left.appTop ((CommRingCat.Under.equalizerFork
        (PullbackSections.originalMap a) (PullbackSections.originalMap b)).ι.right r)) :
    Relation.EqvGen (fun p q : (finiteFiber point).obj Y ↦
      ∃ z : (finiteFiber point).obj Z,
        (finiteFiber point).map a z = p ∧ (finiteFiber point).map b z = q) u v := by
  classical
  obtain ⟨⟨⟨n, m⟩, ⟨α, β⟩, V⟩, p, hp⟩ :=
    (CommonSplitting.affineCover a b).exists_eq (point default)
  let S := CommonSplitting.affineChart a b n m α β V
  let g := CommonSplitting.affineToBase a b n m α β V
  obtain ⟨s, hs, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed g point p hp
  let vY := CommonSplitting.affineYFrame a b n m α β V
  let vZ := CommonSplitting.affineZFrame a b n m α β V
  let hY := CommonSplitting.affineYFrame_fac a b n m α β V
  let hZ := CommonSplitting.affineZFrame_fac a b n m α β V
  let ysec := CommonSplitting.affineYSection a b n m α β V
  let zsec := CommonSplitting.affineZSection a b n m α β V
  obtain ⟨j, hj⟩ := exists_geometric_branch Y n vY g hY s u.left ((Over.w u).trans hs.symm)
  obtain ⟨k, hk⟩ := exists_geometric_branch Y n vY g hY s v.left ((Over.w v).trans hs.symm)
  let E := (CommRingCat.Under.equalizerFork
    (PullbackSections.originalMap a) (PullbackSections.originalMap b)).pt
  let e := CommonSplitting.baseChangedLocalModelIso a b n m α β V
  have hbase : pushout.inr E.hom g.appTop ≫ e.hom =
      CommRingCat.ofHom (RingHom.pi
        (fun _ : SplitFunctions.quotientIndex α β ↦ RingHom.id Γ(S, ⊤))) :=
    (CommonSplitting.baseChangedLocalModelUnderIso a b n m α β V).hom.w
  let ev (i : ULift.{u} (Fin n)) := e.hom ≫
    CommRingCat.ofHom (Pi.evalRingHom _ (SplitFunctions.quotientMk α β i)) ≫ s.appTop
  have hev : ev j = ev k := by
    apply pushout.hom_ext
    · ext r
      change s.appTop (e.hom ((pushout.inl E.hom g.appTop) r)
          (SplitFunctions.quotientMk α β j)) =
        s.appTop (e.hom ((pushout.inl E.hom g.appTop) r)
          (SplitFunctions.quotientMk α β k))
      rw [CommonSplitting.baseChangedLocalModelIso_inl_apply,
        CommonSplitting.baseChangedLocalModelIso_inl_apply]
      change (((ysec j ≫ pullback.fst Y.hom g).appTop) ≫ s.appTop) _ =
        (((ysec k ≫ pullback.fst Y.hom g).appTop) ≫ s.appTop) _
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hj, hk]
      exact h r
    · ext r
      have hb := ConcreteCategory.congr_hom hbase r
      change e.hom ((pushout.inr E.hom g.appTop) r) = (fun _ ↦ r) at hb
      change s.appTop (e.hom ((pushout.inr E.hom g.appTop) r)
          (SplitFunctions.quotientMk α β j)) =
        s.appTop (e.hom ((pushout.inr E.hom g.appTop) r)
          (SplitFunctions.quotientMk α β k))
      rw [hb]
  have h01 : (1 : Γ(Spec (.of K), ⊤)) ≠ 0 := by
    intro he
    have he' := congrArg (Scheme.ΓSpecIso (.of K)).hom he
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using he')
  have hclasses : SplitFunctions.quotientMk α β j = SplitFunctions.quotientMk α β k :=
    function_index_eq_of_iso e s.appTop h01 _ _ hev
  let y (i : ULift.{u} (Fin n)) : (finiteFiber point).obj Y :=
    Over.homMk (s ≫ ysec i ≫ pullback.fst Y.hom g) (by
      change (s ≫ FrameSplitting.overSection Y n vY g hY i ≫
        pullback.fst Y.hom g) ≫ Y.hom = point
      rw [Category.assoc, Category.assoc, pullback.condition,
        FrameSplitting.overSection_snd_assoc, hs])
  let z (i : ULift.{u} (Fin m)) : (finiteFiber point).obj Z :=
    Over.homMk (s ≫ zsec i ≫ pullback.fst Z.hom g) (by
      change (s ≫ FrameSplitting.overSection Z m vZ g hZ i ≫
        pullback.fst Z.hom g) ≫ Z.hom = point
      rw [Category.assoc, Category.assoc, pullback.condition,
        FrameSplitting.overSection_snd_assoc, hs])
  have ha (i) : (finiteFiber point).map a (z i) = y (α i) := by
    apply Over.OverMorphism.ext
    change (s ≫ zsec i ≫ pullback.fst Z.hom g) ≫ a.left =
      s ≫ ysec (α i) ≫ pullback.fst Y.hom g
    have he := CommonSplitting.affine_fixed_a a b n m α β V i
    change zsec i ≫ PullbackSections.pullbackHom g a = ysec (α i) at he
    have he' := congrArg (fun f ↦ s ≫ f ≫ pullback.fst Y.hom g) he
    simpa only [Category.assoc, PullbackSections.pullbackHom_fst,
      PullbackSections.pullbackHom_fst_assoc] using he'
  have hb (i) : (finiteFiber point).map b (z i) = y (β i) := by
    apply Over.OverMorphism.ext
    change (s ≫ zsec i ≫ pullback.fst Z.hom g) ≫ b.left =
      s ≫ ysec (β i) ≫ pullback.fst Y.hom g
    have he := CommonSplitting.affine_fixed_b a b n m α β V i
    change zsec i ≫ PullbackSections.pullbackHom g b = ysec (β i) at he
    have he' := congrArg (fun f ↦ s ≫ f ≫ pullback.fst Y.hom g) he
    simpa only [Category.assoc, PullbackSections.pullbackHom_fst,
      PullbackSections.pullbackHom_fst_assoc] using he'
  have hgen := Quotient.exact hclasses
  change Relation.EqvGen (SplitFunctions.generatingRelation α β) j k at hgen
  have hrel : ∀ i i', Relation.EqvGen (SplitFunctions.generatingRelation α β) i i' →
      Relation.EqvGen (fun p q : (finiteFiber point).obj Y ↦
        ∃ t : (finiteFiber point).obj Z,
          (finiteFiber point).map a t = p ∧ (finiteFiber point).map b t = q) (y i) (y i') := by
    intro i i' hi
    induction hi with
    | rel i i' hi =>
        obtain ⟨t, rfl, rfl⟩ := hi
        exact Relation.EqvGen.rel _ _ ⟨z t, ha t, hb t⟩
    | refl i => exact Relation.EqvGen.refl _
    | symm i i' hi ih => exact Relation.EqvGen.symm _ _ ih
    | trans i i' i'' hi hi' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  have hyj : y j = u := Over.OverMorphism.ext hj
  have hyk : y k = v := Over.OverMorphism.ext hk
  simpa only [hyj, hyk] using hrel j k hgen

/-- Restrict a geometric lift to an open chart containing its base point. -/
theorem exists_restrict_fiber (point : Spec (.of K) ⟶ X) (U : X.Opens)
    (q : Spec (.of K) ⟶ U.toScheme) (hq : q ≫ U.ι = point)
    (Y : X.FiniteEtale) (t : (fiber point).obj Y) :
    ∃ l : (fiber q).obj (FiniteEtale.Coequalizer.restrictedObject Y U),
      l.left ≫ (FiniteEtale.Coequalizer.preimage Y U).ι = t.left := by
  have ht : t.left ≫ Y.hom = point := Over.w t
  have hrange : Set.range t.left ⊆ Set.range (FiniteEtale.Coequalizer.preimage Y U).ι := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨t.left z, ?_⟩, rfl⟩
    change (t.left ≫ Y.hom) z ∈ U
    rw [ht, ← hq]
    exact (q z).property
  let l := IsOpenImmersion.lift (FiniteEtale.Coequalizer.preimage Y U).ι t.left hrange
  have hl : l ≫ (FiniteEtale.Coequalizer.preimage Y U).ι = t.left :=
    IsOpenImmersion.lift_fac _ _ hrange
  refine ⟨Over.homMk l (w := ?_), hl⟩
  apply (cancel_mono U.ι).1
  change l ≫ FiniteEtale.Coequalizer.structureMap Y U ≫ U.ι = q ≫ U.ι
  rw [morphismRestrict_ι, ← Category.assoc, hl, hq, ht]

/- The affine equalizer calculation identifies the geometric fibre of the
quotient with the equivalence relation generated by the two source maps. -/
theorem fiber_eq_of_generated
    (u v : (finiteFiber point).obj Y) :
    Relation.EqvGen (fun p q : (finiteFiber point).obj Y ↦
        ∃ z : (finiteFiber point).obj Z,
          (finiteFiber point).map a z = p ∧
            (finiteFiber point).map b z = q) u v →
      (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) u =
        (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) v := by
  intro h
  have hπ : (finiteFiber point).map a ≫
        (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) =
      (finiteFiber point).map b ≫
        (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) := by
    simpa using congrArg (fun f ↦ (finiteFiber point).map f)
      (FiniteEtale.Coequalizer.condition a b)
  induction h with
  | rel p q hpq =>
      rcases hpq with ⟨z, rfl, rfl⟩
      exact congrArg (fun f ↦ f z) hπ
  | refl p => rfl
  | symm p q h ih => exact ih.symm
  | trans p q r h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two lifts of one quotient point are connected by the generating relation. -/
theorem fiber_eq_to_generated (point : Spec (.of K) ⟶ X) {Z Y : X.FiniteEtale}
    (a b : Z ⟶ Y) (u v : (finiteFiber point).obj Y)
    (h : (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) u =
      (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) v) :
    Relation.EqvGen (fun p q : (finiteFiber point).obj Y ↦
      ∃ z : (finiteFiber point).obj Z,
        (finiteFiber point).map a z = p ∧ (finiteFiber point).map b z = q) u v := by
  let U := affineIndex point
  have hrange : Set.range point ⊆ Set.range (U : X.Opens).ι := by
    rintro _ ⟨z, rfl⟩
    obtain rfl := Subsingleton.elim z (default : Spec (.of K))
    exact X.directedAffineCover.covers (point default)
  let q := IsOpenImmersion.lift (U : X.Opens).ι point hrange
  have hq : q ≫ (U : X.Opens).ι = point := IsOpenImmersion.lift_fac _ _ hrange
  obtain ⟨uU, hu⟩ := exists_restrict_fiber point U q hq Y u
  obtain ⟨vU, hv⟩ := exists_restrict_fiber point U q hq Y v
  let aU := FiniteEtale.Coequalizer.restrictedHom a U
  let bU := FiniteEtale.Coequalizer.restrictedHom b U
  have hchart :
      uU.left ≫ (FiniteEtale.Coequalizer.preimage Y U).toScheme.toSpecΓ ≫
          Spec.map (FiniteEtale.Coequalizer.inclusion a b U) =
      vU.left ≫ (FiniteEtale.Coequalizer.preimage Y U).toScheme.toSpecΓ ≫
          Spec.map (FiniteEtale.Coequalizer.inclusion a b U) := by
    apply (cancel_mono (colimit.ι (FiniteEtale.Coequalizer.gluingData a b).functor U)).1
    have he := congrArg (fun t : (finiteFiber point).obj (FiniteEtale.Coequalizer.obj a b) ↦ t.left) h
    change u.left ≫ FiniteEtale.Coequalizer.quotient a b =
      v.left ≫ FiniteEtale.Coequalizer.quotient a b at he
    calc
      _ = (uU.left ≫ (FiniteEtale.Coequalizer.preimage Y U).ι) ≫
          FiniteEtale.Coequalizer.quotient a b := by
        simp only [Category.assoc, FiniteEtale.Coequalizer.quotient_restrict]
      _ = (vU.left ≫ (FiniteEtale.Coequalizer.preimage Y U).ι) ≫
          FiniteEtale.Coequalizer.quotient a b := by rw [hu, hv, he]
      _ = _ := by
        simp only [Category.assoc, FiniteEtale.Coequalizer.quotient_restrict]
  have he : FiniteEtale.Coequalizer.inclusion a b U ≫ uU.left.appTop =
      FiniteEtale.Coequalizer.inclusion a b U ≫ vU.left.appTop := by
    apply Spec.map_injective
    apply (cancel_epi (Spec (.of K)).toSpecΓ).1
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← Scheme.toSpecΓ_naturality_assoc]
    exact hchart
  letI : IsAffine (U : X.Opens).toScheme := U.property
  have hlocal := generated_of_equalizer_evaluations q aU bU uU vU
    (fun r ↦ ConcreteCategory.congr_hom he r)
  let extend (W : X.FiniteEtale)
      (t : (finiteFiber q).obj (FiniteEtale.Coequalizer.restrictedObject W U)) :
      (finiteFiber point).obj W :=
    Over.homMk (t.left ≫ (FiniteEtale.Coequalizer.preimage W U).ι) (w := by
      have ht : t.left ≫ FiniteEtale.Coequalizer.structureMap W U = q := Over.w t
      change (t.left ≫ (FiniteEtale.Coequalizer.preimage W U).ι) ≫ W.hom = point
      rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ht, hq])
  have hext {W W' : X.FiniteEtale} (f : W ⟶ W')
      (t : (finiteFiber q).obj (FiniteEtale.Coequalizer.restrictedObject W U)) :
      extend W' ((finiteFiber q).map (FiniteEtale.Coequalizer.restrictedHom f U) t) =
        (finiteFiber point).map f (extend W t) := by
    apply Over.OverMorphism.ext
    change (t.left ≫ FiniteEtale.Coequalizer.restrictHom f U) ≫
      (FiniteEtale.Coequalizer.preimage W' U).ι =
      (t.left ≫ (FiniteEtale.Coequalizer.preimage W U).ι) ≫ f.left
    simp [FiniteEtale.Coequalizer.restrictHom, Category.assoc]
  have hrel : ∀ x y : (finiteFiber q).obj (FiniteEtale.Coequalizer.restrictedObject Y U),
      Relation.EqvGen (fun p r ↦ ∃ z,
        (finiteFiber q).map aU z = p ∧ (finiteFiber q).map bU z = r) x y →
      Relation.EqvGen (fun p q : (finiteFiber point).obj Y ↦
        ∃ z : (finiteFiber point).obj Z,
          (finiteFiber point).map a z = p ∧ (finiteFiber point).map b z = q)
        (extend Y x) (extend Y y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        obtain ⟨z, rfl, rfl⟩ := hxy
        exact Relation.EqvGen.rel _ _ ⟨extend Z z, (hext a z).symm, (hext b z).symm⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y hxy ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z hxy hyz ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  have heu : extend Y uU = u := Over.OverMorphism.ext hu
  have hev : extend Y vU = v := Over.OverMorphism.ext hv
  simpa only [heu, hev] using hrel uU vU hlocal

theorem fiber_eq_iff_generated
    (u v : (finiteFiber point).obj Y) :
    ((finiteFiber point).map (FiniteEtale.Coequalizer.π a b) u =
      (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) v) ↔
      Relation.EqvGen (fun p q : (finiteFiber point).obj Y ↦
        ∃ z : (finiteFiber point).obj Z,
          (finiteFiber point).map a z = p ∧
            (finiteFiber point).map b z = q) u v := by
  constructor
  · exact fiber_eq_to_generated point a b u v
  · exact (fiber_eq_of_generated point a b u v)

/- Any cofork is constant on the fibre relation. -/
theorem cofork_eq_of_map_eq
    (c : Cocone (parallelPair a b ⋙ finiteFiber point))
    {u v : (finiteFiber point).obj Y}
    (h : (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) u =
      (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) v) :
    c.ι.app WalkingParallelPair.one u = c.ι.app WalkingParallelPair.one v := by
  have hc : (finiteFiber point).map a ≫ c.ι.app WalkingParallelPair.one =
      (finiteFiber point).map b ≫ c.ι.app WalkingParallelPair.one := by
    calc
      _ = c.ι.app WalkingParallelPair.zero := by
        simpa using c.ι.naturality WalkingParallelPairHom.left
      _ = _ := by
        simpa using (c.ι.naturality WalkingParallelPairHom.right).symm
  have hg := (fiber_eq_iff_generated point a b u v).1 h
  clear h
  induction hg with
  | rel p q hpq =>
      rcases hpq with ⟨z, hzp, hzq⟩
      have hz := congrArg (fun q ↦ q z) hc
      change c.ι.app WalkingParallelPair.one ((finiteFiber point).map a z) =
        c.ι.app WalkingParallelPair.one ((finiteFiber point).map b z) at hz
      simpa [hzp, hzq] using hz
  | refl => rfl
  | symm p q hp ih => exact ih.symm
  | trans p q r hp hq ihp ihq => exact ihp.trans ihq

/-- The relation generated by the two maps on the geometric fibre. -/
def fiberSetoid : Setoid ((finiteFiber point).obj Y) :=
  Relation.EqvGen.setoid (fun p q ↦ ∃ z : (finiteFiber point).obj Z,
    (finiteFiber point).map a z = p ∧ (finiteFiber point).map b z = q)

/-- The canonical map from the relation quotient to the geometric quotient fibre. -/
def quotientMap : Quotient (fiberSetoid point a b) →
    (finiteFiber point).obj (FiniteEtale.Coequalizer.obj a b) :=
  Quotient.lift ((finiteFiber point).map (FiniteEtale.Coequalizer.π a b))
    (fun u v h ↦ fiber_eq_of_generated point a b u v h)

/-- The affine equalizer calculation and lying-over prove this specified map bijective. -/
theorem quotientMap_bijective : Function.Bijective (quotientMap point a b) := by
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro y y' h
    exact Quotient.sound (fiber_eq_to_generated point a b y y' h)
  · intro t
    obtain ⟨y, hy⟩ := fiber_π_surjective point a b t
    exact ⟨Quotient.mk (fiberSetoid point a b) y, hy⟩

/-- Only the relation class is recovered: the inverse is uniquely determined by
`quotientMap`. No individual representative is part of these data. -/
def quotientEquiv : Quotient (fiberSetoid point a b) ≃
    (finiteFiber point).obj (FiniteEtale.Coequalizer.obj a b) :=
  Equiv.ofBijective (quotientMap point a b) (quotientMap_bijective point a b)

/-- A cofork evaluates on classes because it is constant on every quotient fibre. -/
def coforkOnQuotient (c : Cocone (parallelPair a b ⋙ finiteFiber point)) :
    Quotient (fiberSetoid point a b) → c.pt :=
  Quotient.lift (c.ι.app WalkingParallelPair.one) (fun u v h ↦
    cofork_eq_of_map_eq point a b c (fiber_eq_of_generated point a b u v h))

/-- Descend through the unique inverse of the canonical quotient comparison. -/
def desc (c : Cocone (parallelPair a b ⋙ finiteFiber point)) :
    (finiteFiber point).obj (FiniteEtale.Coequalizer.obj a b) ⟶ c.pt :=
  FintypeCat.homMk fun t ↦ coforkOnQuotient point a b c ((quotientEquiv point a b).symm t)

/-- The descent map evaluates a quotient image by the given cofork map. -/
theorem desc_π (c : Cocone (parallelPair a b ⋙ finiteFiber point))
    (y : (finiteFiber point).obj Y) :
    desc point a b c ((finiteFiber point).map (FiniteEtale.Coequalizer.π a b) y) =
      c.ι.app WalkingParallelPair.one y := by
  change coforkOnQuotient point a b c
    ((quotientEquiv point a b).symm
      ((quotientEquiv point a b) (Quotient.mk (fiberSetoid point a b) y))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The geometric quotient carries its actual descent function. -/
def isColimit :
    IsColimit ((finiteFiber point).mapCocone (FiniteEtale.Coequalizer.cofork a b)) where
  desc := desc point a b
  fac := by
    intro c j
    have hone : (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) ≫
          desc point a b c = c.ι.app WalkingParallelPair.one := by
      apply FintypeCat.hom_ext
      exact desc_π point a b c
    cases j with
    | zero =>
        change (finiteFiber point).map a ≫
            (finiteFiber point).map (FiniteEtale.Coequalizer.π a b) ≫
              desc point a b c = c.ι.app WalkingParallelPair.zero
        calc
          _ = (finiteFiber point).map a ≫ c.ι.app WalkingParallelPair.one := by
            rw [hone]
          _ = c.ι.app WalkingParallelPair.zero := by
            simpa using c.ι.naturality WalkingParallelPairHom.left
    | one => exact hone
  uniq := by
    intro c m hm
    apply FintypeCat.hom_ext
    intro t
    obtain ⟨y, rfl⟩ := fiber_π_surjective point a b t
    exact (ConcreteCategory.congr_hom (hm WalkingParallelPair.one) y).trans
      (desc_π point a b c y).symm

end Coequalizer

/-- Preservation of finite coproducts retains the actual branch-evaluation desc. -/
instance preservesFiniteCoproducts : PreservesFiniteCoproducts (finiteFiber point) where
  preserves n :=
    { preservesColimit := fun {F} ↦ by
        let family : ULift.{u} (Fin n) → FiniteEtale X := fun i ↦ F.obj ⟨i.down⟩
        let c : Cocone F :=
          { pt := FiniteEtale.coproduct family
            ι :=
              { app := fun i ↦ FiniteEtale.coproductι family ⟨i.as⟩
                naturality := by
                  intro i j f
                  obtain rfl := IsDiscrete.eq_of_hom f
                  simp } }
        let hc : IsColimit c :=
          { desc := fun t ↦ FiniteEtale.coproductDesc family (fun i ↦ t.ι.app ⟨i.down⟩)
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
        let reindex (t : Cocone (F ⋙ finiteFiber point)) :
            Cocone (Discrete.functor family ⋙ finiteFiber point) :=
          { pt := t.pt
            ι :=
              { app := fun i ↦ t.ι.app ⟨i.as.down⟩
                naturality := by
                  intro i j f
                  obtain rfl := IsDiscrete.eq_of_hom f
                  simp } }
        let mapped : IsColimit ((finiteFiber point).mapCocone c) :=
          { desc := fun t ↦ coproductDesc point family (reindex t)
            fac := by
              intro t i
              exact coproductDesc_fac point family (reindex t) ⟨i.as⟩
            uniq := by
              intro t m hm
              apply FintypeCat.hom_ext
              intro x
              have h := ConcreteCategory.congr_hom (hm ⟨(branch point family x).down⟩)
                (branchPoint point family x)
              change m ((finiteFiber point).map
                (FiniteEtale.coproductι family (branch point family x))
                  (branchPoint point family x)) = _ at h
              rw [branchPoint_fac] at h
              exact h }
        exact preservesColimit_of_preserves_colimit_cocone hc mapped }

/-- Preservation of coequalizers uses the canonical quotient comparison. -/
instance preservesCoequalizers :
    PreservesColimitsOfShape WalkingParallelPair (finiteFiber point) where
  preservesColimit {F} := by
    let a := F.map WalkingParallelPairHom.left
    let b := F.map WalkingParallelPairHom.right
    letI : PreservesColimit (parallelPair a b) (finiteFiber point) :=
      preservesColimit_of_preserves_colimit_cocone (FiniteEtale.Coequalizer.isColimit a b)
        (Coequalizer.isColimit point a b)
    exact preservesColimit_of_iso_diagram (finiteFiber point) (diagramIsoParallelPair F).symm

end FiberColimits

/-- Geometric fibres preserve finite colimits by their actual coproduct and quotient desc maps. -/
instance finiteFiber_preservesFiniteColimits :
    PreservesFiniteColimits (finiteFiber point) :=
  preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts (finiteFiber point)

end AlgebraicGeometry.Scheme.FiniteEtale
