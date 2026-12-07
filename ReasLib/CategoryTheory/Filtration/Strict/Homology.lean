module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import ReasLib.CategoryTheory.Filtration.KernelCokernel.Universal
public import ReasLib.CategoryTheory.Filtration.Strict.Subquotient
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of Strict Complexes of Filtered Objects

For a two-step complex of filtered objects with strict differentials, this file presents the
graded piece of `ker β / im α` as a left homology datum for the associated graded complex.
The resulting comparison with `ShortComplex.homology` is therefore supplied by Mathlib's
canonical homology-data API rather than by an ad hoc isomorphism construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D : DecreasingFilteredObject C}

namespace Graded

namespace ShortComplex

/-- The short complex on the `p`-th graded pieces induced by a two-step filtered complex. -/
noncomputable abbrev of
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (gradedPieceMap f p) (gradedPieceMap g p)
    (gradedPieceMap_comp_zero f g hfg p)

end ShortComplex

namespace Kernel

namespace Cycles

/-- The canonical graded kernel fork associated to a filtered morphism. -/
noncomputable def fork (g : B ⟶ D) (p : ℤ) :
    KernelFork (gradedPieceMap g p) :=
  KernelFork.ofι (gradedPieceMap (kernelι g) p)
    (gradedPieceMap_comp_zero (kernelι g) g (kernelι_comp g) p)

end Cycles

/-- Strictness makes the canonical graded kernel row exact. -/
theorem exact_of_strict (g : B ⟶ D) (hg : Strict g) (p : ℤ) :
    (Graded.Kernel.shortComplex g p).Exact := by
  letI := (strict_iff_coimageImageComparison_isIso g).1 hg
  haveI : IsIso (gradedPieceMap (coimageImageComparison g) p) :=
    (associatedGradedFunctor ⋙ GradedObject.eval p).map_isIso (coimageImageComparison g)
  exact CoimageImageComparison.Graded.Kernel.exact_of_isIso g p

namespace Cycles

/-- Strictness identifies the graded piece of the filtered kernel with the kernel of the
induced map on graded pieces. -/
noncomputable def isLimit_of_strict (g : B ⟶ D) (hg : Strict g) (p : ℤ) :
    IsLimit (fork g p) :=
  Graded.Kernel.isKernel g p (exact_of_strict g hg p)

end Cycles

end Kernel

namespace Cokernel

/-- Strictness makes the canonical graded cokernel row exact. -/
theorem exact_of_strict (f : A ⟶ B) (hf : Strict f) (p : ℤ) :
    (Graded.Cokernel.shortComplex f p).Exact := by
  letI := (strict_iff_coimageImageComparison_isIso f).1 hf
  haveI : IsIso (gradedPieceMap (coimageImageComparison f) p) :=
    (associatedGradedFunctor ⋙ GradedObject.eval p).map_isIso (coimageImageComparison f)
  exact CoimageImageComparison.Graded.Cokernel.exact_of_isIso f p

end Cokernel

namespace ShortComplex

namespace Cycles

/-- The boundary map from `gr^p A` to the canonical graded cycles object. -/
noncomputable def boundaryTo
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (hg : Strict g) (p : ℤ) :
    A.gradedPiece p ⟶ (kernel g).gradedPiece p :=
  (Kernel.Cycles.isLimit_of_strict g hg p).lift
    (KernelFork.ofι (gradedPieceMap f p) (gradedPieceMap_comp_zero f g hfg p))

/-- The boundary-to-cycles map followed by the graded kernel inclusion is the original graded
boundary map. -/
theorem boundaryTo_comp_kernel
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (hg : Strict g) (p : ℤ) :
    boundaryTo f g hfg hg p ≫ gradedPieceMap (kernelι g) p =
      gradedPieceMap f p := by
  exact (Kernel.Cycles.isLimit_of_strict g hg p).fac
    (KernelFork.ofι (gradedPieceMap f p) (gradedPieceMap_comp_zero f g hfg p))
    WalkingParallelPair.zero

/-- The boundary-to-cycles map is the graded piece of the canonical filtered kernel lift. -/
theorem boundaryTo_eq_kernelLift
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (hg : Strict g) (p : ℤ) :
    boundaryTo f g hfg hg p = gradedPieceMap (kernelLift g f hfg) p := by
  haveI := Graded.Kernel.mono g p
  apply (cancel_mono (gradedPieceMap (kernelι g) p)).1
  rw [boundaryTo_comp_kernel, ← gradedPieceMap_comp, kernelLift_kernelι]

end Cycles

namespace Homology

/-- The canonical projection from graded cycles to the graded piece of `ker g / im f`. -/
noncomputable def projection
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (p : ℤ) :
    (kernel g).gradedPiece p ⟶
      (DecreasingFilteredObject.Subobject.Subquotient.object B
        (image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg))).gradedPiece p :=
  gradedPieceMap
    (DecreasingFilteredObject.Subobject.Subquotient.map B
      (image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg))) p

set_option backward.isDefEq.respectTransparency false in
/-- Graded boundaries vanish under the canonical projection to the graded subquotient. -/
theorem boundaryTo_comp_projection
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hg : Strict g) (p : ℤ) :
    Cycles.boundaryTo f g hfg hg p ≫ projection f g hfg p = 0 := by
  rw [Cycles.boundaryTo_eq_kernelLift]
  let h := image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg)
  let q := DecreasingFilteredObject.Subobject.Subquotient.map B h
  have hz : kernelLift g f hfg ≫ q = 0 := by
    apply Hom.ext
    apply (cancel_mono (CategoryTheory.subobjectSubquotientSubobject h).arrow).1
    change ((kernelLift g f hfg).hom ≫ CategoryTheory.subobjectToSubquotient h) ≫
      (CategoryTheory.subobjectSubquotientSubobject h).arrow = 0 ≫ _
    rw [zero_comp, Category.assoc]
    erw [CategoryTheory.subobjectToSubquotient_comp_subobjectSubquotientInclusion]
    rw [← Category.assoc]
    have hl : (kernelLift g f hfg).hom ≫ (kernelSubobject g.hom).arrow = f.hom :=
      congrArg Hom.hom (kernelLift_kernelι g f hfg)
    rw [hl]
    calc
      f.hom ≫ cokernel.π (imageSubobject f.hom).arrow =
          (factorThruImageSubobject f.hom ≫ (imageSubobject f.hom).arrow) ≫
            cokernel.π (imageSubobject f.hom).arrow :=
        congrArg (fun t : A.obj ⟶ B.obj ↦ t ≫ cokernel.π (imageSubobject f.hom).arrow)
          (imageSubobject_arrow_comp f.hom).symm
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  change gradedPieceMap (kernelLift g f hfg) p ≫ gradedPieceMap q p = 0
  exact gradedPieceMap_comp_zero (kernelLift g f hfg) q hz p

/-- The canonical projection from graded cycles to `gr^p (ker g / im f)` is an epimorphism:
it is the graded piece of the strict quotient map `ker g ⟶ ker g / im f`. -/
instance epi_projection
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (p : ℤ) :
    Epi (projection f g hfg p) := by
  let h := image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg)
  let q := DecreasingFilteredObject.Subobject.Subquotient.map B h
  haveI : Epi (q.stageMap p) := DecreasingFilteredObject.Subobject.Subquotient.stageMap_epi B h p
  change Epi (Limits.cokernel.desc _ (q.stageMap p ≫ Limits.cokernel.π _) _)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- For strict differentials, the row `gr^p A ⟶ gr^p (ker g) ⟶ gr^p (ker g / im f)` is exact.
The boundary map need not be a monomorphism (e.g. `f = 0`), so this row is not short exact. -/
theorem exact
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hf : Strict f) (hg : Strict g) (p : ℤ) :
    (ShortComplex.mk (Cycles.boundaryTo f g hfg hg p)
      (projection f g hfg p)
      (boundaryTo_comp_projection f g hfg hg p)).Exact := by
  let h := image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg)
  let Y := kernelSubobject g.hom
  let X := imageSubobject f.hom
  let U := B.subobject Y
  let Q := DecreasingFilteredObject.Subobject.Subquotient.object B h
  let q : U ⟶ Q := DecreasingFilteredObject.Subobject.Subquotient.map B h
  let J := CategoryTheory.subobjectSubquotientSubobject h
  let l : A ⟶ U := kernelLift g f hfg
  have hl : l.hom ≫ Y.arrow = f.hom := congrArg Hom.hom (kernelLift_kernelι g f hfg)
  haveI : ∀ k : ℤ, Epi (q.stageMap k) :=
    fun k ↦ DecreasingFilteredObject.Subobject.Subquotient.stageMap_epi B h k
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T z hz
  change T ⟶ U.gradedPiece p at z
  change z ≫ gradedPieceMap q p = 0 at hz
  obtain ⟨T₁, e₁, he₁, x, hx⟩ :=
    surjective_up_to_refinements_of_epi (Limits.cokernel.π (U.filtration.succInclusion p)) z
  have hxq : (x ≫ q.stageMap p) ≫ Limits.cokernel.π (Q.filtration.succInclusion p) = 0 := by
    have hcomm : Limits.cokernel.π (U.filtration.succInclusion p) ≫ gradedPieceMap q p =
        q.stageMap p ≫ Limits.cokernel.π (Q.filtration.succInclusion p) := by
      simp only [gradedPieceMap, Limits.cokernel.map, Limits.cokernel.π_desc]
    rw [Category.assoc, ← hcomm, ← Category.assoc, ← hx, Category.assoc]
    change e₁ ≫ (z ≫ gradedPieceMap q p) = 0
    rw [hz, comp_zero]
  let y := (CategoryTheory.ShortComplex.exact_cokernel (Q.filtration.succInclusion p)).lift
    (x ≫ q.stageMap p) hxq
  have hy : y ≫ Q.filtration.succInclusion p = x ≫ q.stageMap p :=
    (CategoryTheory.ShortComplex.exact_cokernel (Q.filtration.succInclusion p)).lift_f _ _
  obtain ⟨T₂, e₂, he₂, t, ht⟩ := surjective_up_to_refinements_of_epi (q.stageMap (p + 1)) y
  let d := e₂ ≫ x - t ≫ U.filtration.succInclusion p
  have hd : d ≫ q.stageMap p = 0 := by
    dsimp only [d]
    rw [Preadditive.sub_comp, sub_eq_zero]
    have hn : U.filtration.succInclusion p ≫ q.stageMap p =
        q.stageMap (p + 1) ≫ Q.filtration.succInclusion p := succInclusion_naturality q p
    calc
      (e₂ ≫ x) ≫ q.stageMap p = e₂ ≫ (y ≫ Q.filtration.succInclusion p) := by
        rw [Category.assoc, hy]
      _ = (t ≫ q.stageMap (p + 1)) ≫ Q.filtration.succInclusion p := by
        rw [← Category.assoc, ht]
      _ = (t ≫ U.filtration.succInclusion p) ≫ q.stageMap p := by
        simpa only [Category.assoc] using t ≫= hn.symm
  let k := d ≫ (U.filtration.stage p).arrow ≫ Y.arrow
  have hk : k ≫ Limits.cokernel.π X.arrow = 0 := by
    dsimp only [k]
    simp only [Category.assoc]
    dsimp only [X, Y]
    erw [← CategoryTheory.subobjectToSubquotient_comp_subobjectSubquotientInclusion h]
    change d ≫ (U.filtration.stage p).arrow ≫ q.hom ≫ J.arrow = 0
    rw [← Category.assoc ((U.filtration.stage p).arrow) q.hom J.arrow,
      ← stageMap_arrow q p]
    simp only [Category.assoc]
    rw [← Category.assoc d (q.stageMap p), hd, zero_comp]
  have hX : X.Factors k := by
    refine (CategoryTheory.Subobject.factors_iff _ _).2
      ⟨(CategoryTheory.ShortComplex.exact_cokernel X.arrow).lift k hk, ?_⟩
    exact (CategoryTheory.ShortComplex.exact_cokernel X.arrow).lift_f k hk
  have hB : (B.filtration.stage p).Factors k := by
    change (B.filtration.stage p).Factors
      (d ≫ ((U.filtration.stage p).arrow ≫ Y.arrow))
    exact CategoryTheory.Subobject.factors_of_factors_right d (B.subobjectι_preserves Y p)
  have hI : (imageSubobject ((A.filtration.stage p).arrow ≫ f.hom)).Factors k := by
    have hf' : imageSubobject ((A.filtration.stage p).arrow ≫ f.hom) =
        X ⊓ B.filtration.stage p := hf p
    rw [hf']
    exact (CategoryTheory.Subobject.inf_factors _).2 ⟨hX, hB⟩
  let v := (imageSubobject ((A.filtration.stage p).arrow ≫ f.hom)).factorThru k hI
  obtain ⟨T₃, e₃, he₃, a, ha⟩ := surjective_up_to_refinements_of_epi
    (factorThruImageSubobject ((A.filtration.stage p).arrow ≫ f.hom)) v
  have hak : e₃ ≫ k = a ≫ (A.filtration.stage p).arrow ≫ f.hom := by
    rw [← CategoryTheory.Subobject.factorThru_arrow _ k hI, ← Category.assoc,
      ha, Category.assoc, imageSubobject_arrow_comp]
  have had : (e₃ ≫ d) ≫ (U.filtration.stage p).arrow =
      (a ≫ l.stageMap p) ≫ (U.filtration.stage p).arrow := by
    apply (cancel_mono Y.arrow).1
    have hla : l.stageMap p ≫ (U.filtration.stage p).arrow ≫ Y.arrow =
        (A.filtration.stage p).arrow ≫ f.hom := by
      rw [← Category.assoc, stageMap_arrow, Category.assoc, hl]
    simp only [Category.assoc]
    rw [hla]
    simpa only [k, Category.assoc] using hak
  have had' : e₃ ≫ d = a ≫ l.stageMap p := (cancel_mono (U.filtration.stage p).arrow).1 had
  refine ⟨T₃, e₃ ≫ e₂ ≫ e₁, inferInstance,
    a ≫ Limits.cokernel.π (A.filtration.succInclusion p), ?_⟩
  change (e₃ ≫ e₂ ≫ e₁) ≫ z =
    (a ≫ Limits.cokernel.π (A.filtration.succInclusion p)) ≫ Cycles.boundaryTo f g hfg hg p
  simp only [Cycles.boundaryTo_eq_kernelLift]
  change (e₃ ≫ e₂ ≫ e₁) ≫ z =
    (a ≫ Limits.cokernel.π (A.filtration.succInclusion p)) ≫ gradedPieceMap l p
  simp only [Category.assoc, hx, gradedPieceMap, Limits.cokernel.map,
    Limits.cokernel.π_desc]
  rw [← Category.assoc a, ← had']
  dsimp only [d]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
    Limits.cokernel.condition, comp_zero, sub_zero]

/-- The canonical projection from graded cycles to `gr^p (ker g / im f)` is the cokernel of
the graded boundary-to-cycles map. -/
noncomputable def projectionIsCokernel
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hf : Strict f) (hg : Strict g) (p : ℤ) :
    IsColimit
      (CokernelCofork.ofπ (projection f g hfg p)
        (boundaryTo_comp_projection f g hfg hg p)) :=
  (exact f g hfg hf hg p).gIsCokernel

/-- The graded subquotient `gr^p (ker g / im f)` as concrete left homology data for the graded
short complex. -/
@[stacks 0128]
noncomputable def data
  (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hf : Strict f) (hg : Strict g) (p : ℤ) :
    (Graded.ShortComplex.of f g hfg p).LeftHomologyData where
  K := (kernel g).gradedPiece p
  H := (DecreasingFilteredObject.Subobject.Subquotient.object B
    (image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg))).gradedPiece p
  i := gradedPieceMap (kernelι g) p
  π := projection f g hfg p
  wi := gradedPieceMap_comp_zero (kernelι g) g (kernelι_comp g) p
  hi := Kernel.Cycles.isLimit_of_strict g hg p
  wπ := boundaryTo_comp_projection f g hfg hg p
  hπ := projectionIsCokernel f g hfg hf hg p

/-- The canonical identification of `gr^p (ker g / im f)` with the homology of the graded short
complex. -/
@[stacks 0128]
noncomputable def iso
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hf : Strict f) (hg : Strict g) (p : ℤ) :
    (DecreasingFilteredObject.Subobject.Subquotient.object B
      (image_le_kernel f.hom g.hom (hom_comp_eq_zero f g hfg))).gradedPiece p ≅
      (Graded.ShortComplex.of f g hfg p).homology :=
  (data f g hfg hf hg p).homologyIso.symm

end Homology

end ShortComplex

end Graded

end CategoryTheory.DecreasingFilteredObject.Hom

namespace CategoryTheory.DecreasingFilteredObject.Hom.Graded

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Cokernel

/-- The canonical graded cokernel of a strict map, assembled degreewise. -/
noncomputable def associated_isColimit_of_strict {A B : DecreasingFilteredObject C} (f : A ⟶ B) (hf : DecreasingFilteredObject.Hom.Strict f) :
    IsColimit (CokernelCofork.ofπ (DecreasingFilteredObject.Hom.associatedGradedMap
      (DecreasingFilteredObject.Hom.toCokernel f))
      (show DecreasingFilteredObject.Hom.associatedGradedMap f ≫
        DecreasingFilteredObject.Hom.associatedGradedMap (DecreasingFilteredObject.Hom.toCokernel f) = 0 from by
        ext p
        exact DecreasingFilteredObject.Hom.gradedPieceMap_comp_zero f
          (DecreasingFilteredObject.Hom.toCokernel f) (DecreasingFilteredObject.Hom.comp_toCokernel f) p)) := by
  let hp (p : ℤ) := DecreasingFilteredObject.Hom.Graded.Cokernel.isCokernel f p
    (DecreasingFilteredObject.Hom.Graded.Cokernel.exact_of_strict f hf p)
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} k hk p ↦ (hp p).desc (CokernelCofork.ofπ (k p) (congrFun hk p))) ?_ ?_
  · intro Z k hk
    ext p
    exact (hp p).fac (CokernelCofork.ofπ (k p) (congrFun hk p)) WalkingParallelPair.one
  · intro Z k hk m hm
    ext p
    apply Cofork.IsColimit.hom_ext (hp p)
    exact (congrFun hm p).trans
      ((hp p).fac (CokernelCofork.ofπ (k p) (congrFun hk p)) WalkingParallelPair.one).symm

end Cokernel

namespace Kernel

/-- The canonical graded kernel of a strict map, assembled degreewise. -/
noncomputable def associated_isLimit_of_strict {B D : DecreasingFilteredObject C} (g : B ⟶ D) (hg : DecreasingFilteredObject.Hom.Strict g) :
    IsLimit (KernelFork.ofι (DecreasingFilteredObject.Hom.associatedGradedMap
      (DecreasingFilteredObject.Hom.kernelι g))
      (show DecreasingFilteredObject.Hom.associatedGradedMap (DecreasingFilteredObject.Hom.kernelι g) ≫
        DecreasingFilteredObject.Hom.associatedGradedMap g = 0 from by
        ext p
        exact DecreasingFilteredObject.Hom.gradedPieceMap_comp_zero
          (DecreasingFilteredObject.Hom.kernelι g) g (DecreasingFilteredObject.Hom.kernelι_comp g) p)) := by
  let hp (p : ℤ) := DecreasingFilteredObject.Hom.Graded.Kernel.isKernel g p
    (DecreasingFilteredObject.Hom.Graded.Kernel.exact_of_strict g hg p)
  refine KernelFork.IsLimit.ofι _ _
    (fun {Z} k hk p ↦ (hp p).lift (KernelFork.ofι (k p) (congrFun hk p))) ?_ ?_
  · intro Z k hk
    ext p
    exact (hp p).fac (KernelFork.ofι (k p) (congrFun hk p)) WalkingParallelPair.zero
  · intro Z k hk m hm
    ext p
    apply Fork.IsLimit.hom_ext (hp p)
    exact (congrFun hm p).trans
      ((hp p).fac (KernelFork.ofι (k p) (congrFun hk p)) WalkingParallelPair.zero).symm

end Kernel

end CategoryTheory.DecreasingFilteredObject.Hom.Graded
