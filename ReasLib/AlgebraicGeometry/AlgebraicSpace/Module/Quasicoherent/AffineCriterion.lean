module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.LocalPresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Descent for base-change-compatible affine module presheaves

The descent argument takes place on the actual affine étale site. Its coefficient
Čech complex is that of the global-sections rings of a finite affine étale cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Presheaf Opposite AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineEtale.NativeCriterion

open AffineSectionCoordinates
open SheafOfModules.LocalPresentation

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- Every morphism of the actual affine étale site is étale on source schemes. -/
theorem chartMap_etale {V U : affineEtaleSite X} (f : V ⟶ U) :
    AlgebraicGeometry.Etale f.hom.left.left := by
  apply etale_of_comp V.obj.hom U.obj.hom f.hom.left
  · simpa using V.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.left)
  · simpa using U.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.left)
  · exact (smallEtaleSite.w f.hom).symm

/-- Every covering sieve contains a finite jointly surjective affine étale family.
The family is allowed to be empty when the base chart is empty. -/
theorem finite_refinement {U : affineEtaleSite X} {T : Sieve U}
    (hT : T ∈ affineEtaleTopology X U) :
    ∃ (n : ℕ) (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U),
      (affineEtaleSite.finiteFamily V f).Covers ∧ ∀ i, T (f i) := by
  classical
  let G := affineEtaleInclusion X
  have hp : T.functorPushforward G ∈ smallEtaleTopology X (G.obj U) :=
    (affineEtaleInclusion_coverPreserving X).cover_preserve hT
  let A := Σ V : affineEtaleSite X, {f : V ⟶ U // T f}
  let W (i : A) := i.1
  let g (i : A) : W i ⟶ U := i.2.1
  have he (i : A) : AlgebraicGeometry.Etale (g i).hom.left.left :=
    chartMap_etale (g i)
  have hits (x : U.obj.left.left) : ∃ i : A, x ∈ Set.range (g i).hom.left.left := by
    obtain ⟨V, f, hf, hTf, y, hy⟩ :=
      affineEtaleInclusion_covering_point hp U (𝟙 _) x
    have hfT : (T.functorPushforward G).functorPullback G f := by
      change (T.functorPushforward G) f.hom
      simpa only [Category.comp_id] using hTf
    rw [Sieve.functorPullback_functorPushforward_eq] at hfT
    exact ⟨⟨V, f, hfT⟩, y, hy⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : A ↦ Set.range (g i).hom.left.left)
    (fun i ↦ by
      letI := he i
      exact (Scheme.Hom.isOpenMap (g i).hom.left.left).isOpen_range)
    (by intro x _; simpa only [Set.mem_iUnion] using hits x)
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin s
  let e : Fin n ≃ s := e₀.symm
  let V : Fin n → affineEtaleSite X := fun i ↦ W (e i).val
  let f : ∀ i, V i ⟶ U := fun i ↦ g (e i).val
  refine ⟨n, V, f, ?_, fun i ↦ (e i).val.2.property⟩
  intro x
  have hx := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨i, hi, y, hy⟩ := hx
  refine ⟨e.symm ⟨i, hi⟩, ?_⟩
  change x ∈ Set.range (g (e (e.symm ⟨i, hi⟩)).val).hom.left.left
  rw [Equiv.apply_symm_apply]
  exact ⟨y, hy⟩

/-- The actual scheme fiber product, with its two morphisms of affine charts. -/
def overlapCone {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    PullbackCone f g := by
  let a := f.hom.left.left
  let b := g.hom.left.left
  let P := pullback a b
  let POver : Over S := Over.mk (pullback.fst a b ≫ V.obj.left.hom)
  let p₁ : POver ⟶ V.obj.left := Over.homMk (pullback.fst a b) rfl
  let p₂ : POver ⟶ W.obj.left := Over.homMk (pullback.snd a b) (by
    change pullback.snd a b ≫ W.obj.left.hom = pullback.fst a b ≫ V.obj.left.hom
    rw [← f.hom.left.w, ← g.hom.left.w, ← Category.assoc,
      ← Category.assoc, pullback.condition])
  letI := chartMap_etale g
  letI : AlgebraicGeometry.Etale p₁.left := inferInstanceAs
    (AlgebraicGeometry.Etale (pullback.fst a b))
  letI : IsAffine POver.left := inferInstanceAs (IsAffine P)
  letI : AlgebraicSpace.Etale V.obj.hom := V.obj.prop
  letI : AlgebraicSpace.Etale ((ofOverFunctor S).map p₁ ≫ V.obj.hom) :=
    smallEtaleSite.etale_precomp p₁ V.obj.hom
  let chart : affineEtaleSite X := affineEtaleSite.mk
    ((ofOverFunctor S).map p₁ ≫ V.obj.hom)
  let first : chart ⟶ V := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk p₁ trivial rfl)
  let second : chart ⟶ W := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk p₂ trivial (by
      have fw : yoneda.map f.hom.left ≫ U.obj.hom = V.obj.hom := f.hom.w
      have gw : yoneda.map g.hom.left ≫ U.obj.hom = W.obj.hom := g.hom.w
      change yoneda.map p₂ ≫ W.obj.hom = yoneda.map p₁ ≫ V.obj.hom
      rw [← fw, ← gw, ← Category.assoc, ← Category.assoc,
        ← yoneda.map_comp, ← yoneda.map_comp]
      congr 2
      ext : 1
      exact (pullback.condition (f := a) (g := b)).symm))
  exact PullbackCone.mk first second (by
    apply ObjectProperty.hom_ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    ext : 1
    exact pullback.condition)

/-- The canonical map to the actual overlap from any commuting pair of chart maps. -/
def overlapLift {V W U T : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U)
    (a : T ⟶ V) (b : T ⟶ W) (h : a ≫ f = b ≫ g) :
    T ⟶ (overlapCone f g).pt := by
  have hscheme : a.hom.left.left ≫ f.hom.left.left =
      b.hom.left.left ≫ g.hom.left.left :=
    congrArg (fun k ↦ k.hom.left.left) h
  let l := pullback.lift a.hom.left.left b.hom.left.left hscheme
  let p : T.obj.left ⟶ (overlapCone f g).pt.obj.left := Over.homMk l (by
    dsimp [l, overlapCone]
    rw [pullback.lift_fst_assoc, a.hom.left.w])
  exact ObjectProperty.homMk (MorphismProperty.CostructuredArrow.homMk p trivial (by
    change yoneda.map p ≫ (yoneda.map (Over.homMk (pullback.fst _ _) rfl)) ≫
      V.obj.hom = T.obj.hom
    rw [← Functor.map_comp_assoc]
    have hp : p ≫ Over.homMk (pullback.fst _ _) rfl = a.hom.left := by
      ext : 1
      exact pullback.lift_fst _ _ _
    rw [hp]
    exact a.hom.w))

@[simp] theorem overlapLift_fst {V W U T : affineEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ U) (a : T ⟶ V) (b : T ⟶ W)
    (h : a ≫ f = b ≫ g) : overlapLift f g a b h ≫ (overlapCone f g).fst = a := by
  apply ObjectProperty.hom_ext
  apply MorphismProperty.CostructuredArrow.Hom.ext
  ext : 1
  exact pullback.lift_fst _ _ _

@[simp] theorem overlapLift_snd {V W U T : affineEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ U) (a : T ⟶ V) (b : T ⟶ W)
    (h : a ≫ f = b ≫ g) : overlapLift f g a b h ≫ (overlapCone f g).snd = b := by
  apply ObjectProperty.hom_ext
  apply MorphismProperty.CostructuredArrow.Hom.ext
  ext : 1
  exact pullback.lift_snd _ _ _

variable (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X)))

/-- On an empty affine chart the coefficient ring is the zero ring, so every
module of sections is zero; base-change compatibility is not needed. -/
theorem sections_subsingleton_of_empty (U : affineEtaleSite X) [IsEmpty U.obj.left.left] :
    Subsingleton (F.obj (op U)) :=
  Module.subsingleton Γ(U.obj.left.left, ⊤) (F.obj (op U))

/-- Restriction with its target expressed as the original additive group of
sections, independently of the scalar-restriction module structure. -/
abbrev restrictSections {V U : affineEtaleSite X} (f : V ⟶ U) :
    F.obj (op U) →+ F.obj (op V) :=
  (F.map f.op).hom.toAddMonoidHom

theorem restrictSections_smul {V U : affineEtaleSite X} (f : V ⟶ U)
    (r : Γ(U.obj.left.left, ⊤)) (m : F.obj (op U)) :
    restrictSections F f (r • m) = f.hom.left.left.appTop r • restrictSections F f m :=
  F.map_smul f.op r m

/-- The canonical base-change map in the ordinary tensor coordinates of the
actual global-sections rings. -/
abbrev tensorToSections {V U : affineEtaleSite X} (f : V ⟶ U) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    Γ(V.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] F.obj (op U) →+ F.obj (op V) :=
  (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F f.op).hom.toAddMonoidHom

@[simp]
theorem tensorToSections_tmul {V U : affineEtaleSite X} (f : V ⟶ U)
    (r : Γ(V.obj.left.left, ⊤)) (m : F.obj (op U)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    tensorToSections F f (r ⊗ₜ[Γ(U.obj.left.left, ⊤)] m) = r • (F.map f.op m : F.obj (op V)) :=
  PresheafOfModules.BaseChange.map_tmul (commStructurePresheaf X) F f.op r m

/-- Naturality of the canonical tensor comparison, including both coefficients
and sections. -/
theorem tensorToSections_restrict_tmul {W V U : affineEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ V) (r : Γ(V.obj.left.left, ⊤)) (m : F.obj (op U)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    letI := (g ≫ f).hom.left.left.appTop.hom.toAlgebra
    F.map g.op (tensorToSections F f (r ⊗ₜ[Γ(U.obj.left.left, ⊤)] m)) =
      tensorToSections F (g ≫ f) (g.hom.left.left.appTop r ⊗ₜ[Γ(U.obj.left.left, ⊤)] m) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI := (g ≫ f).hom.left.left.appTop.hom.toAlgebra
  rw [tensorToSections_tmul, tensorToSections_tmul, F.map_smul]
  congr 1
  exact (F.map_comp_apply f.op g.op m).symm

-- Reducing the geometric overlap and both coefficient-ring views is expensive.
set_option maxHeartbeats 800000 in
/-- The coefficient Čech differential becomes the difference of the two
presheaf restrictions on the actual overlaps. -/
theorem cechDifference_toSections {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
    ∀ (x : ∀ i, Γ((V i).obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] F.obj (op U))
      (i j : Fin n),
    tensorToSections F ((overlapCone (f i) (f j)).fst ≫ f i)
      ((affineEtaleSite.finiteFamily V f).cechDifference (F.obj (op U)) x i j) =
      restrictSections F (overlapCone (f i) (f j)).fst (tensorToSections F (f i) (x i)) -
        restrictSections F (overlapCone (f i) (f j)).snd (tensorToSections F (f j) (x j)) := by
  letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
  intro x i j
  let D := affineEtaleSite.finiteFamily V f
  let M := F.obj (op U)
  let C := overlapCone (f i) (f j)
  letI := (C.fst ≫ f i).hom.left.left.appTop.hom.toAlgebra
  have h (y : (∀ i, Γ((V i).obj.left.left, ⊤)) ⊗[Γ(U.obj.left.left, ⊤)] M) :
      tensorToSections F (C.fst ≫ f i) (D.cechDifference M (D.cechZeroEquiv M y) i j) =
        restrictSections F C.fst (tensorToSections F (f i) (D.cechZeroEquiv M y i)) -
          restrictSections F C.snd (tensorToSections F (f j) (D.cechZeroEquiv M y j)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply, sub_zero]
    | tmul a m =>
      erw [D.cechDifference_tmul]
      change tensorToSections F (C.fst ≫ f i)
          ((C.fst.hom.left.left.appTop (a i) - C.snd.hom.left.left.appTop (a j)) ⊗ₜ[_] m) =
        restrictSections F C.fst (tensorToSections F (f i) (a i ⊗ₜ[_] m)) -
          restrictSections F C.snd (tensorToSections F (f j) (a j ⊗ₜ[_] m))
      erw [TensorProduct.sub_tmul, map_sub, tensorToSections_tmul, tensorToSections_tmul,
        tensorToSections_tmul, tensorToSections_tmul, restrictSections_smul, restrictSections_smul]
      congr 1
      · exact congrArg (fun z ↦ C.fst.hom.left.left.appTop (a i) • z)
          (F.map_comp_apply (f i).op C.fst.op m)
      · apply congrArg (fun z ↦ C.snd.hom.left.left.appTop (a j) • z)
        exact (F.congr_map_apply (congrArg Quiver.Hom.op C.condition) m).trans
          (F.map_comp_apply (f j).op C.snd.op m)
    | add y z hy hz =>
      simp only [map_add, Pi.add_apply] at *
      exact (congrArg₂ (· + ·) hy hz).trans (sub_add_sub_comm _ _ _ _)
  have hh := h ((D.cechZeroEquiv M).symm x)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh

set_option maxHeartbeats 800000 in
/-- Base-change compatibility gives unique gluing for every finite jointly
surjective affine étale family, including the empty family over an empty chart. -/
theorem finiteFamily_existsUnique
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (s : ∀ i, F.obj (op (V i)))
    (hs : ∀ (i j : Fin n) (W : affineEtaleSite X) (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j → F.map a.op (s i) = F.map b.op (s j)) :
    ∃! t : F.obj (op U), ∀ i, F.map (f i).op t = s i := by
  classical
  letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
  let D := affineEtaleSite.finiteFamily V f
  let M := F.obj (op U)
  have bij {W Y : affineEtaleSite X} (g : W ⟶ Y) :
      Function.Bijective (tensorToSections F g) := by
    letI : IsIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F g.op) := hF g.op
    exact (asIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F g.op)).toLinearEquiv.bijective
  letI (i : Fin n) : IsIso
      (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F (f i).op) := hF (f i).op
  let e (i : Fin n) :=
    (asIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F (f i).op)).toLinearEquiv
  let x (i : Fin n) := (e i).symm (s i)
  have hx (i : Fin n) : tensorToSections F (f i) (x i) = s i :=
    (e i).apply_symm_apply (s i)
  have hdiff : D.cechDifference M x = 0 := by
    ext i j
    let C := overlapCone (f i) (f j)
    apply (bij (C.fst ≫ f i)).injective
    change tensorToSections F (C.fst ≫ f i) (D.cechDifference M x i j) =
      tensorToSections F (C.fst ≫ f i) 0
    erw [map_zero, cechDifference_toSections, hx i, hx j]
    exact sub_eq_zero.mpr (hs i j C.pt C.fst C.snd C.condition)
  obtain ⟨m, hm, hu⟩ := affineEtaleSite.finiteFamily_moduleCech_existsUnique
    V f (fun i ↦ chartMap_etale (f i)) hc M x hdiff
  refine ⟨m, ?_, ?_⟩
  · intro i
    have h := congrArg (fun y ↦ tensorToSections F (f i) (y i)) hm
    change tensorToSections F (f i) ((1 : Γ((V i).obj.left.left, ⊤)) ⊗ₜ[_] m) =
      tensorToSections F (f i) (x i) at h
    erw [tensorToSections_tmul, one_smul, hx i] at h
    exact h
  · intro t ht
    apply hu
    funext i
    apply (bij (f i)).injective
    erw [AffineFamilyOver.cechAugmentation_apply, tensorToSections_tmul, one_smul, ht i, hx i]

theorem finiteFamily_isSheafFor
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows V f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact finiteFamily_existsUnique F hF V f hc x (fun i j W a b hab ↦ hx i j W a b hab)

theorem isSeparatedFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSeparatedFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, V, f, hc, hf⟩ := finite_refinement hR
  have h := (finiteFamily_isSheafFor F hF V f hc).isSeparatedFor
  have hle : Presieve.ofArrows V f ≤ R.arrows := by
    rintro W a ⟨i⟩
    exact hf i
  intro x t₁ t₂ ht₁ ht₂
  exact h _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

theorem isSheafFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, V, f, hc, hf⟩ := finite_refinement hR
  let T := Sieve.generate (Presieve.ofArrows V f)
  have hT : Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) T.arrows :=
    (Presieve.isSheafFor_iff_generate _).mp (finiteFamily_isSheafFor F hF V f hc)
  have hle : T.arrows ≤ R.arrows := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W a ⟨i⟩
    exact hf i
  apply Presieve.isSheafFor_subsieve_aux _ hle hT
  intro W a ha
  exact isSeparatedFor_cover F hF ((affineEtaleTopology X).pullback_stable a
    (affineEtaleSite.finiteFamily_mem_topology V f
      (fun i ↦ chartMap_etale (f i)) hc))

/-- A module presheaf on the actual affine étale site which commutes with
base change is a sheaf. No quasi-coherent comparison equivalence is used. -/
theorem isSheaf_of_baseChangeCompatible
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F) :
    Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf := by
  apply addGrp_isSheaf_of_elements
  intro U R hR
  exact isSheafFor_cover F hF hR

/-- A constant-index pointwise free sheaf on the affine slice. Its sheaf proof
is restriction of the affine free sheaf, rather than exactness of sections. -/
def localFreeSheaf (U : affineEtaleSite X) (I : Type u) :
    SheafOfModules.{u} ((affineStructureSheaf X).over U) :=
  (asSheaf (PresheafOfModules.BaseChange.freeConst (commStructurePresheaf X) I)
    (isSheaf_of_baseChangeCompatible _
      (freeConst_baseChangeCompatible (commStructurePresheaf X) I))).over U

/-- Standard basis coordinates identify the slice's constant-index free sheaf
with its pointwise free module presheaf. -/
def localFreeIso (U : affineEtaleSite X) (I : Type u) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U) I ≅ localFreeSheaf U I :=
  pointwiseFreeIso _ I (localFreeSheaf U I).isSheaf

variable (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)

/-- The actual generator map on the localized ringed site, with index `F(U)`. -/
def localSheafGenerators (U : affineEtaleSite X) :
    localFreeSheaf U (F.obj (op U)) ⟶
      (asSheaf F (isSheaf_of_baseChangeCompatible F hF)).over U :=
  ⟨localGenerators (commStructurePresheaf X) F U⟩

/-- The actual relation map, indexed by the kernel of evaluation at `U`. -/
def localSheafRelations (U : affineEtaleSite X) :
    localFreeSheaf U (LinearMap.ker
        (moduleGenerators Γ(U.obj.left.left, ⊤) (F.obj (op U))).hom) ⟶
      localFreeSheaf U (F.obj (op U)) :=
  ⟨localRelations (commStructurePresheaf X) F U⟩

set_option maxHeartbeats 800000 in
theorem localSheafRelations_comp (U : affineEtaleSite X) :
    localSheafRelations F U ≫ localSheafGenerators F hF U = 0 := by
  apply SheafOfModules.hom_ext
  change localRelations (commStructurePresheaf X) F U ≫
    localGenerators (commStructurePresheaf X) F U = 0
  exact localRelations_comp (commStructurePresheaf X) F U

/-- The sheaf cokernel follows from the already proved *presheaf* cokernel.
In particular, no preservation of arbitrary sheaf cokernels by sections is assumed. -/
def localSheafPresentationIsColimit (U : affineEtaleSite X) :
    IsColimit (CokernelCofork.ofπ (localSheafGenerators F hF U)
      (localSheafRelations_comp F hF U)) := by
  apply isColimitOfReflects (SheafOfModules.forget _)
  refine (CokernelCofork.isColimitMapCoconeEquiv _ (SheafOfModules.forget _)).symm ?_
  exact localPresheafPresentationIsColimit (commStructurePresheaf X) F U hF

/-- The fixed relation matrix, transported only through the specified basis isomorphisms. -/
def localFreeRelations (U : affineEtaleSite X) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U)
        (LinearMap.ker (moduleGenerators Γ(U.obj.left.left, ⊤) (F.obj (op U))).hom) ⟶
      SheafOfModules.free (F.obj (op U)) :=
  (localFreeIso U _).hom ≫ localSheafRelations F U ≫ (localFreeIso U _).inv

def localFreeGenerators (U : affineEtaleSite X) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U) (F.obj (op U)) ⟶
      (asSheaf F (isSheaf_of_baseChangeCompatible F hF)).over U :=
  (localFreeIso U _).hom ≫ localSheafGenerators F hF U

theorem localFreeRelations_comp (U : affineEtaleSite X) :
    localFreeRelations F U ≫ localFreeGenerators F hF U = 0 := by
  simp only [localFreeRelations, localFreeGenerators, Category.assoc,
    Iso.inv_hom_id_assoc, localSheafRelations_comp, comp_zero]

/-- The free-sheaf cofork is colimit by the explicit pointwise presentation and
the two fixed basis isomorphisms. -/
def localFreePresentationIsColimit (U : affineEtaleSite X) :
    IsColimit (CokernelCofork.ofπ (localFreeGenerators F hF U)
      (localFreeRelations_comp F hF U)) :=
  IsCokernel.ofIso (f := localSheafRelations F U) (localSheafPresentationIsColimit F hF U) _
    (localFreeIso U _).symm (localFreeIso U _).symm (Iso.refl _)
    (by simp [localFreeRelations]) (by simp [localFreeGenerators])

/-- The canonical presentation of the restriction to each affine chart. The
generators and relations come from the real free module presentation of `F(U)`. -/
def localPresentation (U : affineEtaleSite X) :
    ((asSheaf F (isSheaf_of_baseChangeCompatible F hF)).over U).Presentation :=
  SheafOfModules.presentationOfIsCokernelFree (localFreeRelations F U)
    (localFreeGenerators F hF U) (localFreeRelations_comp F hF U)
      (localFreePresentationIsColimit F hF U)

/-- All affine charts form the tautological covering family; each carries the
constant-index free presentation constructed above. -/
def quasicoherentData :
    (asSheaf F (isSheaf_of_baseChangeCompatible F hF)).QuasicoherentData where
  I := affineEtaleSite X
  X := id
  coversTop _ := GrothendieckTopology.covering_of_eq_top _ (by simp)
  presentation U := localPresentation F hF U

/-- The presentation carried by the native quasi-coherent datum at the chart `U`.

This is an abbreviation for the actual field of `quasicoherentData`; keeping the
field visible is useful to consumers which need the displayed generators and
relations rather than only the existence of a presentation. -/
abbrev quasicoherentDataPresentation (U : affineEtaleSite X) :
    ((asSheaf F (isSheaf_of_baseChangeCompatible F hF)).over U).Presentation :=
  (quasicoherentData F hF).presentation U

/-- The native datum uses the canonical local presentation constructed above. -/
theorem quasicoherentData_presentation_eq_localPresentation
    (U : affineEtaleSite X) :
    quasicoherentDataPresentation F hF U = localPresentation F hF U := rfl

/-- The actual generator arrow stored in the native datum. -/
def quasicoherentDataGenerators (U : affineEtaleSite X) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U)
        (quasicoherentDataPresentation F hF U).generators.I ⟶
      (asSheaf F (isSheaf_of_baseChangeCompatible F hF)).over U :=
  (quasicoherentDataPresentation F hF U).generators.π

/-- The actual relation arrow stored in the native datum, before evaluation. -/
def quasicoherentDataRelations (U : affineEtaleSite X) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U)
        (quasicoherentDataPresentation F hF U).relations.I ⟶
      SheafOfModules.free (R := (affineStructureSheaf X).over U)
        (quasicoherentDataPresentation F hF U).generators.I :=
  (quasicoherentDataPresentation F hF U).relations.π ≫
    kernel.ι (quasicoherentDataPresentation F hF U).generators.π

theorem quasicoherentDataRelations_comp_generators (U : affineEtaleSite X) :
    quasicoherentDataRelations F hF U ≫ quasicoherentDataGenerators F hF U = 0 := by
  simp [quasicoherentDataRelations, quasicoherentDataGenerators]

/-- The augmentation after evaluation at an actual object of the affine slice. -/
def quasicoherentDataPresentationAugmentation (U : affineEtaleSite X)
    (V : (Over U)ᵒᵖ) :
    (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj
        (quasicoherentDataPresentation F hF U).generators.I ⟶
      ((asSheaf F (isSheaf_of_baseChangeCompatible F hF)).over U).val.obj V :=
  presentationAugmentation U (quasicoherentDataPresentation F hF U) V

/-- The relation matrix of the actual native presentation at `V`. -/
def quasicoherentDataPresentationMatrix (U : affineEtaleSite X)
    (V : (Over U)ᵒᵖ) :
    (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj
        (quasicoherentDataPresentation F hF U).relations.I ⟶
      (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj
        (quasicoherentDataPresentation F hF U).generators.I :=
  matrix U (presentationDiagram (quasicoherentDataPresentation F hF U)).differential V

/-- The evaluated native cofork, with its actual relation matrix and augmentation. -/
def quasicoherentDataPresentationCofork (U : affineEtaleSite X)
    (V : (Over U)ᵒᵖ) :
    CokernelCofork (quasicoherentDataPresentationMatrix F hF U V) :=
  presentationCoordinateCofork U (quasicoherentDataPresentation F hF U) V

/-- The evaluated native cofork has the genuine `ModuleCat` cokernel universal property. -/
def quasicoherentDataPresentationIsColimit (U : affineEtaleSite X)
    (V : (Over U)ᵒᵖ) :
    IsColimit (quasicoherentDataPresentationCofork F hF U V) :=
  presentationCoordinateIsColimit U (quasicoherentDataPresentation F hF U) V

@[simp]
theorem quasicoherentDataPresentation_augmentation_coordinates
    (U : affineEtaleSite X) (V : (Over U)ᵒᵖ)
    (m : (SheafOfModules.free (R := (affineStructureSheaf X).over U)
      (quasicoherentDataPresentation F hF U).generators.I).val.obj V) :
    quasicoherentDataPresentationAugmentation F hF U V
        ((coordinates U (quasicoherentDataPresentation F hF U).generators.I V).hom m) =
      (quasicoherentDataPresentation F hF U).generators.π.val.app V m :=
  presentationAugmentation_coordinates U (quasicoherentDataPresentation F hF U) V m

@[simp]
theorem quasicoherentDataPresentation_coordinates_basis
    (U : affineEtaleSite X) (V : (Over U)ᵒᵖ)
    (i : ((quasicoherentData F hF).presentation U).generators.I) :
    (coordinates U (quasicoherentDataPresentation F hF U).generators.I V).hom
        ((SheafOfModules.freeSection
          (R := (affineStructureSheaf X).over U) i).val V) =
      ModuleCat.freeMk i :=
  coordinates_basis U (quasicoherentDataPresentation F hF U).generators.I V i

theorem quasicoherentDataPresentation_matrix_basis
    (U : affineEtaleSite X) (V : (Over U)ᵒᵖ)
    (i : ((quasicoherentData F hF).presentation U).relations.I) :
    quasicoherentDataPresentationMatrix F hF U V (ModuleCat.freeMk i) =
      (coordinates U (quasicoherentDataPresentation F hF U).generators.I V).hom
        ((presentationDiagram (quasicoherentDataPresentation F hF U)).differential.val.app V
          ((SheafOfModules.freeSection
            (R := (affineStructureSheaf X).over U) i).val V)) :=
  matrix_basis U (presentationDiagram (quasicoherentDataPresentation F hF U)).differential V i

theorem quasicoherentDataPresentation_matrix_restriction_basis
    (U : affineEtaleSite X) {V W : (Over U)ᵒᵖ}
    (f : V ⟶ W)
    (i : ((quasicoherentData F hF).presentation U).relations.I) :
    (sliceFreeSheaf U (quasicoherentDataPresentation F hF U).generators.I).val.map f
        (quasicoherentDataPresentationMatrix F hF U V (ModuleCat.freeMk i)) =
      quasicoherentDataPresentationMatrix F hF U W (ModuleCat.freeMk i) :=
  matrix_restriction_basis U (presentationDiagram (quasicoherentDataPresentation F hF U)).differential f i

theorem quasicoherentDataPresentation_matrix_comp_augmentation
    (U : affineEtaleSite X) (V : (Over U)ᵒᵖ) :
    quasicoherentDataPresentationMatrix F hF U V ≫
        quasicoherentDataPresentationAugmentation F hF U V = 0 :=
  presentationMatrix_comp_augmentation U (quasicoherentDataPresentation F hF U) V

/-- Base-change-compatible presheaves are quasi-coherent on the native affine
étale ringed site. Sheafhood and local presentations are both constructed here. -/
theorem isQuasicoherent_of_baseChangeCompatible
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F) :
    ∃ h : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf,
      (asSheaf F h).IsQuasicoherent :=
  ⟨isSheaf_of_baseChangeCompatible F hF, ⟨⟨quasicoherentData F hF⟩⟩⟩

section SheafEqualizer


/-- Composition of restrictions in their unchanged additive coordinates. -/
theorem restrictSections_comp {U V W : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ V)
    (m : F.obj (op U)) :
    restrictSections F g (restrictSections F f m) = restrictSections F (g ≫ f) m :=
  (F.map_comp_apply f.op g.op m).symm

/-- Augmentation by the actual restriction maps, for any finite chart family. -/
def sectionsAugmentation {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    F.obj (op U) →+ ∀ i, F.obj (op (V i)) where
  toFun m i := F.map (f i).op m
  map_zero' := by funext i; exact map_zero _
  map_add' x y := by funext i; exact map_add _ x y

/-- Difference of the two genuine overlap restrictions (no coefficient comparison). -/
def sectionsDifference {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    (∀ i, F.obj (op (V i))) →+
      ∀ i j, F.obj (op (overlapCone (f i) (f j)).pt) where
  toFun s i j := restrictSections F (overlapCone (f i) (f j)).fst (s i) -
    restrictSections F (overlapCone (f i) (f j)).snd (s j)
  map_zero' := by ext i j; simp
  map_add' x y := by
    funext i j
    change restrictSections F _ (x i + y i) - restrictSections F _ (x j + y j) =
      (restrictSections F _ (x i) - restrictSections F _ (x j)) +
        (restrictSections F _ (y i) - restrictSections F _ (y j))
    rw [map_add, map_add]
    abel

/-- Overlap compatibility implies compatibility with every commuting pair. -/
theorem sectionsDifference_compatible {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (s : ∀ i, F.obj (op (V i))) (hs : sectionsDifference F V f s = 0)
    (i j : Fin n) (W : affineEtaleSite X) (a : W ⟶ V i) (b : W ⟶ V j)
    (h : a ≫ f i = b ≫ f j) : F.map a.op (s i) = F.map b.op (s j) := by
  have hij : restrictSections F (overlapCone (f i) (f j)).fst (s i) =
      restrictSections F (overlapCone (f i) (f j)).snd (s j) :=
    sub_eq_zero.mp (congrFun (congrFun hs i) j)
  have hh := congrArg (fun x ↦ restrictSections F (overlapLift (f i) (f j) a b h) x) hij
  rw [restrictSections_comp, restrictSections_comp] at hh
  have ha := congrArg (fun k : W ⟶ V i ↦ restrictSections F k (s i))
    (overlapLift_fst (f i) (f j) a b h)
  have hb := congrArg (fun k : W ⟶ V j ↦ restrictSections F k (s j))
    (overlapLift_snd (f i) (f j) a b h)
  exact ha.symm.trans (hh.trans hb)

/-- Unique gluing from sheafhood alone, including the empty covering. -/
theorem sheaf_sections_existsUnique
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (s : ∀ i, F.obj (op (V i))) (hs : sectionsDifference F V f s = 0) :
    ∃! t : F.obj (op U), sectionsAugmentation F V f t = s := by
  let E := AddCommGrpCat.free.obj PUnit.{u + 1}
  let lift {Y : affineEtaleSite X} (m : F.obj (op Y)) : E ⟶ F.presheaf.obj (op Y) :=
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun _ ↦ m))
  have hl {Y : affineEtaleSite X} (m : F.obj (op Y)) :
      lift m (FreeAbelianGroup.of PUnit.unit) = m := by
    exact FreeAbelianGroup.lift_apply_of _ _
  have hm {Y Z : affineEtaleSite X} (k : Y ⟶ Z) (m : F.obj (op Z)) :
      lift m ≫ F.presheaf.map k.op = lift (restrictSections F k m) := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro z
    cases z
    change restrictSections F k (lift m (FreeAbelianGroup.of PUnit.unit)) =
      lift (restrictSections F k m) (FreeAbelianGroup.of PUnit.unit)
    exact (congrArg (fun x ↦ restrictSections F k x) (hl m)).trans (hl _).symm
  have hh := hF.existsUnique_amalgamation_ofArrows f
    (affineEtaleSite.finiteFamily_mem_topology V f (fun i ↦ chartMap_etale (f i)) hc)
    (fun i ↦ lift (s i)) (fun {Y i j} a b h ↦ by
      rw [hm, hm]
      exact congrArg lift (sectionsDifference_compatible F V f s hs i j Y a b h))
  obtain ⟨t, ht, hu⟩ := hh
  refine ⟨t (FreeAbelianGroup.of PUnit.unit), ?_, ?_⟩
  · funext i
    exact (congrArg (fun k : E ⟶ F.presheaf.obj (op (V i)) ↦
      k (FreeAbelianGroup.of PUnit.unit)) (ht i)).trans (hl _)
  · intro y hy
    have he : lift y = t := hu (lift y) (fun i ↦ by
      rw [hm]
      exact congrArg lift (congrFun hy i))
    exact (hl y).symm.trans (congrArg (fun k : E ⟶ F.presheaf.obj (op U) ↦
      k (FreeAbelianGroup.of PUnit.unit)) he)

/-- The sheaf section augmentation is injective on any actual finite cover. -/
theorem sheaf_sectionsAugmentation_injective
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    Function.Injective (sectionsAugmentation F V f) := by
  intro x y hxy
  have hz : sectionsDifference F V f (sectionsAugmentation F V f x) = 0 := by
    ext i j
    change restrictSections F (overlapCone (f i) (f j)).fst (restrictSections F (f i) x) -
      restrictSections F (overlapCone (f i) (f j)).snd (restrictSections F (f j) x) = 0
    rw [restrictSections_comp, restrictSections_comp,
      (overlapCone (f i) (f j)).condition, sub_self]
  obtain ⟨t, ht, hu⟩ := sheaf_sections_existsUnique F hF V f hc _ hz
  exact (hu x rfl).trans (hu y hxy.symm).symm

/-- Image equals kernel for the actual section maps of a sheaf. -/
theorem sheaf_sections_exact
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    Function.Exact (sectionsAugmentation F V f) (sectionsDifference F V f) := by
  intro s
  constructor
  · intro hs
    obtain ⟨t, ht, _⟩ := sheaf_sections_existsUnique F hF V f hc s hs
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    ext i j
    change restrictSections F (overlapCone (f i) (f j)).fst (restrictSections F (f i) t) -
      restrictSections F (overlapCone (f i) (f j)).snd (restrictSections F (f j) t) = 0
    rw [restrictSections_comp, restrictSections_comp,
      (overlapCone (f i) (f j)).condition, sub_self]

/-- Sections on a chart, regarded as a module over the base chart by restriction. -/
abbrev sectionsModule {U V : affineEtaleSite X} (f : V ⟶ U) :
    ModuleCat Γ(U.obj.left.left, ⊤) :=
  (ModuleCat.restrictScalars f.hom.left.left.appTop.hom).obj (F.obj (op V))

/-- The same actual augmentation, retaining linearity over the base ring. -/
def sectionsAugmentationLinear {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    F.obj (op U) →ₗ[Γ(U.obj.left.left, ⊤)] ∀ i, sectionsModule F (f i) where
  toFun := sectionsAugmentation F V f
  map_add' := map_add _
  map_smul' r m := by
    funext i
    exact F.map_smul (f i).op r m

/-- The overlap difference, linear over the base chart's ring. -/
def sectionsDifferenceLinear {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    (∀ i, sectionsModule F (f i)) →ₗ[Γ(U.obj.left.left, ⊤)]
      ∀ i j, sectionsModule F ((overlapCone (f i) (f j)).fst ≫ f i) where
  toFun := sectionsDifference F V f
  map_add' := map_add _
  map_smul' r s := by
    funext i j
    let C := overlapCone (f i) (f j)
    change restrictSections F C.fst ((f i).hom.left.left.appTop r • s i) -
      restrictSections F C.snd ((f j).hom.left.left.appTop r • s j) =
      (C.fst ≫ f i).hom.left.left.appTop r •
        (restrictSections F C.fst (s i) - restrictSections F C.snd (s j))
    rw [restrictSections_smul, restrictSections_smul, smul_sub]
    congr 1
    have h := congrArg (fun k ↦ k.hom.left.left.appTop r) C.condition
    exact congrArg (fun a ↦ a • restrictSections F C.snd (s j)) h.symm

/-- Flat base change preserves the sheaf's actual section equalizer.
The finite products here are the products of sections, not coefficient Čech modules. -/
theorem sheaf_sections_tensor_exact
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
    {U W : affineEtaleSite X} (g : W ⟶ U) {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    letI := g.hom.left.left.appTop.hom.toAlgebra
    Function.Injective ((sectionsAugmentationLinear F V f).lTensor Γ(W.obj.left.left, ⊤)) ∧
      Function.Exact ((sectionsAugmentationLinear F V f).lTensor Γ(W.obj.left.left, ⊤))
        ((sectionsDifferenceLinear F V f).lTensor Γ(W.obj.left.left, ⊤)) := by
  letI := g.hom.left.left.appTop.hom.toAlgebra
  letI := chartMap_etale g
  letI : Module.Flat Γ(U.obj.left.left, ⊤) Γ(W.obj.left.left, ⊤) :=
    g.hom.left.left.flat_appTop
  exact ⟨Module.Flat.lTensor_preserves_injective_linearMap _
      (sheaf_sectionsAugmentation_injective F hF V f hc),
    Module.Flat.lTensor_exact _ (sheaf_sections_exact F hF V f hc)⟩

/-- The canonical finite product interchange for the section modules.
This includes `Fin 0`; its inverse is the explicit finite sum in `piRight`. -/
def sectionsTensorProductEquiv {U W : affineEtaleSite X} (g : W ⟶ U) {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    letI := g.hom.left.left.appTop.hom.toAlgebra
    Γ(W.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] (∀ i, sectionsModule F (f i)) ≃ₗ[Γ(U.obj.left.left, ⊤)]
      ∀ i, Γ(W.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] sectionsModule F (f i) := by
  letI := g.hom.left.left.appTop.hom.toAlgebra
  exact TensorProduct.piRight _ _ _ _

@[simp] theorem sectionsTensorProductEquiv_tmul {U W : affineEtaleSite X}
    (g : W ⟶ U) {n : ℕ} (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (r : Γ(W.obj.left.left, ⊤)) (s : ∀ i, sectionsModule F (f i)) :
    letI := g.hom.left.left.appTop.hom.toAlgebra
    sectionsTensorProductEquiv F g V f (r ⊗ₜ s) = fun i ↦ r ⊗ₜ s i := rfl

/-- Finite product interchange on the actual pairwise overlaps. -/
def overlapSectionsTensorProductEquiv {U W : affineEtaleSite X} (g : W ⟶ U) {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    letI := g.hom.left.left.appTop.hom.toAlgebra
    Γ(W.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)]
        (∀ i j, sectionsModule F ((overlapCone (f i) (f j)).fst ≫ f i)) ≃ₗ[Γ(U.obj.left.left, ⊤)]
      ∀ i j, Γ(W.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)]
        sectionsModule F ((overlapCone (f i) (f j)).fst ≫ f i) := by
  letI := g.hom.left.left.appTop.hom.toAlgebra
  exact TensorProduct.piRight _ _ _ _ ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ TensorProduct.piRight _ _ _ _)

/-- Transport of an injective exact pair through specified linear coordinates. -/
theorem transportSectionsExact {R : Type u} [CommRing R]
    {A B C B' C' : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup B'] [AddCommGroup C'] [Module R A] [Module R B] [Module R C]
    [Module R B'] [Module R C'] (a : A →ₗ[R] B) (d : B →ₗ[R] C)
    (e : B ≃ₗ[R] B') (e' : C ≃ₗ[R] C')
    (h : Function.Injective a ∧ Function.Exact a d) :
    Function.Injective (e.toLinearMap ∘ₗ a) ∧
      Function.Exact (e.toLinearMap ∘ₗ a) (e'.toLinearMap ∘ₗ d ∘ₗ e.symm.toLinearMap) := by
  refine ⟨e.injective.comp h.1, ?_⟩
  intro s
  change e' (d (e.symm s)) = 0 ↔ _
  rw [← e'.map_zero, e'.injective.eq_iff, h.2]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by change e (a t) = s; rw [ht, e.apply_symm_apply]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by
      apply e.injective
      change e (a t) = s at ht
      simpa only [e.apply_symm_apply] using ht⟩

set_option maxHeartbeats 800000 in
/-- After finite product interchange, flat tensoring still gives an equalizer. -/
theorem sheaf_sections_tensor_product_exact
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
    {U W : affineEtaleSite X} (g : W ⟶ U) {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    letI := g.hom.left.left.appTop.hom.toAlgebra
    let a := (sectionsTensorProductEquiv F g V f).toLinearMap ∘ₗ
      (sectionsAugmentationLinear F V f).lTensor Γ(W.obj.left.left, ⊤)
    let d := (overlapSectionsTensorProductEquiv F g V f).toLinearMap ∘ₗ
      (sectionsDifferenceLinear F V f).lTensor Γ(W.obj.left.left, ⊤) ∘ₗ
        (sectionsTensorProductEquiv F g V f).symm.toLinearMap
    Function.Injective a ∧ Function.Exact a d := by
  letI := g.hom.left.left.appTop.hom.toAlgebra
  exact transportSectionsExact
    ((sectionsAugmentationLinear F V f).lTensor Γ(W.obj.left.left, ⊤))
    ((sectionsDifferenceLinear F V f).lTensor Γ(W.obj.left.left, ⊤))
    (sectionsTensorProductEquiv F g V f) (overlapSectionsTensorProductEquiv F g V f)
    (sheaf_sections_tensor_exact F hF g V f hc)

end SheafEqualizer

end AlgebraicGeometry.AlgebraicSpace.AffineEtale.NativeCriterion
