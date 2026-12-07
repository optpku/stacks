module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologySequence
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.Localization.Finiteness
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Triangulated
public import Mathlib.CategoryTheory.Functor.OfSequence

@[expose] public section

/-!
# Extending pseudo-coherent derived modules

Pseudo-coherent derived modules on quasi-compact open subschemes of affine schemes admit
bounded-above, termwise finite-free extensions to the ambient scheme.
-/

open AlgebraicGeometry CategoryTheory RingedSpace.Hom.IsFlat

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.ModuleDerived.PseudoCoherent

/-! The algebraic attaching step in the proof of Stacks 08EE.  The closed map `β` is
an input: in particular, this construction does not select generators using an unproved
existence assertion.  The finite principal cover and clearing of denominators are needed
to supply such inputs with the required local surjectivity. -/

namespace ExtensionStep

/-! ### The lower boundary and the stupid upper tail

The tail retains the original terms in degrees at least `r`.  Its cone maps to the
boundary in degree `r - 1` by the original differential on the second cone summand.
No splitting of a kernel or choice of a representative is involved.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits HomologicalComplex CochainComplex

variable {A : Type*} [Category A] [Abelian A]

noncomputable abbrev finiteFreeTail (K : CochainComplex A ℤ) (r : ℤ) :
    CochainComplex A ℤ :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE r)

/-- The retained terms are the original terms, including the endpoint. -/
noncomputable def finiteFreeTail_termIso (K : CochainComplex A ℤ) (r i : ℤ)
    (hi : r ≤ i) : (finiteFreeTail K r).X i ≅ K.X i :=
  K.stupidTruncXIso _ (i := (i - r).natAbs) (by
    dsimp
    rw [Int.natAbs_of_nonneg (by omega), add_sub_cancel])

theorem finiteFreeTail_isZero (K : CochainComplex A ℤ) (r i : ℤ) (hi : i < r) :
    IsZero ((finiteFreeTail K r).X i) := by
  apply K.isZero_stupidTrunc_X
  exact (ComplexShape.notMem_range_embeddingUpIntGE_iff r i).2 hi

/-- Stupid truncation retains the upper bound of the original representative. -/
theorem finiteFreeTail_isStrictlyLE (K : CochainComplex A ℤ) (r b : ℤ)
    [K.IsStrictlyLE b] : (finiteFreeTail K r).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_cases hr : r ≤ i
  · exact (CochainComplex.isZero_of_isStrictlyLE K b i).of_iso
      (finiteFreeTail_termIso K r i hr)
  · exact finiteFreeTail_isZero K r i (by omega)

/-- Compatibility of the retained-term isomorphisms with the original differential. -/
theorem finiteFreeTail_termIso_hom_d (K : CochainComplex A ℤ) (r : ℤ)
    (n m : ℕ) (i j : ℤ)
    (hi : (ComplexShape.embeddingUpIntGE r).f n = i)
    (hj : (ComplexShape.embeddingUpIntGE r).f m = j) :
    (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE r) hi).hom ≫ K.d i j =
      (finiteFreeTail K r).d i j ≫
        (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE r) hj).hom := by
  subst i j
  simp only [HomologicalComplex.stupidTruncXIso, eqToIso_refl, Iso.trans_refl]
  let e := ComplexShape.embeddingUpIntGE r
  change ((K.restriction e).extendXIso e (i := n) rfl).hom ≫ K.d (e.f n) (e.f m) =
    ((K.restriction e).extend e).d (e.f n) (e.f m) ≫
      ((K.restriction e).extendXIso e (i := m) rfl).hom
  rw [HomologicalComplex.extend_d_eq _ _ rfl rfl]
  simp [HomologicalComplex.restriction, Category.assoc]

/-- The canonical inclusion of the stupid upper tail. -/
noncomputable def tailInclusion (K : CochainComplex A ℤ) (r : ℤ) :
    finiteFreeTail K r ⟶ K where
  f i := if hi : r ≤ i then (finiteFreeTail_termIso K r i hi).hom else 0
  comm' i j hij := by
    classical
    by_cases hi : r ≤ i
    · have hj : r ≤ j := by change i + 1 = j at hij; omega
      have hni : (ComplexShape.embeddingUpIntGE r).f (i-r).natAbs = i := by
        dsimp; rw [Int.natAbs_of_nonneg (by omega), add_sub_cancel]
      have hnj : (ComplexShape.embeddingUpIntGE r).f (j-r).natAbs = j := by
        dsimp; rw [Int.natAbs_of_nonneg (by omega), add_sub_cancel]
      simp only [dif_pos hi, dif_pos hj]
      exact finiteFreeTail_termIso_hom_d K r _ _ i j hni hnj
    · exact (finiteFreeTail_isZero K r i (by omega)).eq_of_src _ _

/-- Every retained component of the specified tail inclusion is invertible. -/
theorem tailInclusion_f_isIso (K : CochainComplex A ℤ) (r i : ℤ) (hi : r ≤ i) :
    IsIso ((tailInclusion K r).f i) := by
  dsimp [tailInclusion]
  simp only [dif_pos hi]
  infer_instance

/-- The endpoint kernel of the actual stupid tail is the original endpoint kernel.
Its forward map is induced by the specified inclusion, rather than a chosen isomorphism. -/
theorem tailInclusion_cyclesMap_isIso (K : CochainComplex A ℤ) (r : ℤ) :
    IsIso (cyclesMap (tailInclusion K r) r) := by
  apply ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
    ((shortComplexFunctor A (ComplexShape.up ℤ) r).map (tailInclusion K r))
  · exact tailInclusion_f_isIso K r r le_rfl
  · letI : IsIso ((tailInclusion K r).f ((ComplexShape.up ℤ).next r)) :=
      tailInclusion_f_isIso K r _ (by simp)
    change Mono ((tailInclusion K r).f ((ComplexShape.up ℤ).next r))
    infer_instance

noncomputable def finiteFreeTail_boundaryIso (K : CochainComplex A ℤ) (r : ℤ) :
    (finiteFreeTail K r).cycles r ≅ K.cycles r := by
  letI := tailInclusion_cyclesMap_isIso K r
  exact asIso (cyclesMap (tailInclusion K r) r)

@[reassoc (attr := simp)]
theorem finiteFreeTail_boundaryIso_hom_iCycles (K : CochainComplex A ℤ) (r : ℤ) :
    (finiteFreeTail_boundaryIso K r).hom ≫ K.iCycles r =
      (finiteFreeTail K r).iCycles r ≫ (tailInclusion K r).f r :=
  cyclesMap_i (tailInclusion K r) r

noncomputable abbrev boundary (K : CochainComplex A ℤ) (r : ℤ) := K.cycles r

noncomputable abbrev boundaryInclusion (K : CochainComplex A ℤ) (r : ℤ) := K.iCycles r

noncomputable abbrev tailTriangle (K : CochainComplex A ℤ) (r : ℤ) :=
  CochainComplex.mappingCone (tailInclusion K r)

/-- On the second summand in degree `r-1`, the comparison is `d^(r-1)`
factored through its kernel in degree `r`.  It is zero on the first summand. -/
noncomputable def tailBoundaryComparison (K : CochainComplex A ℤ) (r : ℤ) :
    tailTriangle K r ⟶ (CochainComplex.singleFunctor A (r - 1)).obj (boundary K r) := by
  let p := (mappingCone.snd (tailInclusion K r)).v (r-1) (r-1) (add_zero _) ≫
    K.toCycles (r-1) r
  apply HomologicalComplex.mkHomToSingle p
  intro i hi
  change i + 1 = r - 1 at hi
  dsimp [p, tailTriangle]
  rw [← Category.assoc, mappingCone.d_snd_v _ _ _ hi, Preadditive.add_comp]
  simp only [Category.assoc, K.d_toCycles, comp_zero, add_zero]
  have hz := finiteFreeTail_isZero K r (r-1) (by omega)
  have hf : (tailInclusion K r).f (r-1) = 0 := hz.eq_of_src _ _
  simp [hf]

/-- The comparison uses the original differential, with the cone's standard sign convention. -/
@[reassoc (attr := simp)]
theorem tailBoundaryComparison_f (K : CochainComplex A ℤ) (r : ℤ) :
    (tailBoundaryComparison K r).f (r - 1) ≫
      (singleObjXSelf (ComplexShape.up ℤ) (r - 1) (boundary K r)).hom =
    (mappingCone.snd (tailInclusion K r)).v (r - 1) (r - 1) (add_zero _) ≫
      K.toCycles (r - 1) r := by
  simp [tailBoundaryComparison, HomologicalComplex.mkHomToSingle_f, Category.assoc]

/-- The same explicit comparison with the source-facing shift notation.
A sheaf in degree `r-1` is `single 0` shifted by `1-r`. -/
noncomputable def tailBoundaryComparisonShifted (K : CochainComplex A ℤ) (r : ℤ) :
    tailTriangle K r ⟶
      ((CochainComplex.singleFunctor A 0).obj (boundary K r))⟦1-r⟧ :=
  tailBoundaryComparison K r ≫
    ((CochainComplex.singleFunctors A).shiftIso (1-r) (r-1) 0 (by omega)).inv.app
      (boundary K r)

@[reassoc (attr := simp)]
theorem tailBoundaryComparisonShifted_comp (K : CochainComplex A ℤ) (r : ℤ) :
    tailBoundaryComparisonShifted K r ≫
      ((CochainComplex.singleFunctors A).shiftIso (1-r) (r-1) 0 (by omega)).hom.app
        (boundary K r) = tailBoundaryComparison K r := by
  simp [tailBoundaryComparisonShifted]

/-- The degree identification needed for the flat-cokernel argument is
`opcycles (r-1) ≅ cycles r`, requiring exactness in both adjacent degrees. -/
theorem boundary_opcyclesToCycles_isIso (K : CochainComplex A ℤ) (r : ℤ)
    (hprev : K.ExactAt (r-1)) (hr : K.ExactAt r) :
    IsIso (K.opcyclesToCycles (r-1) r) := by
  have hs := HomologicalComplex.HomologySequence.composableArrows₃_exact
    K (r-1) r (by change r-1+1=r; omega)
  have hm := (hs.exact 0).mono_g
    (hprev.isZero_homology.eq_of_src _ _)
  have he := (hs.exact 1).epi_f
    (hr.isZero_homology.eq_of_tgt _ _)
  change Mono (K.opcyclesToCycles (r-1) r) at hm
  change Epi (K.opcyclesToCycles (r-1) r) at he
  letI := hm
  letI := he
  exact isIso_of_mono_of_epi _

noncomputable def boundaryOpcyclesIso (K : CochainComplex A ℤ) (r : ℤ)
    (hprev : K.ExactAt (r-1)) (hr : K.ExactAt r) :
    K.opcycles (r-1) ≅ boundary K r := by
  letI := boundary_opcyclesToCycles_isIso K r hprev hr
  exact asIso (K.opcyclesToCycles (r-1) r)

/-- Exactness below the cutoff identifies the cone with the boundary single complex.
The hypothesis concerns the original complex, not the comparison's homology map. -/
theorem tailBoundaryComparison_quasiIso (K : CochainComplex A ℤ) (r : ℤ)
    (hbelow : ∀ i : ℤ, i ≤ r → K.ExactAt i) :
    QuasiIso (tailBoundaryComparison K r) := sorry

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits HomologicalComplex CochainComplex CochainComplex.HomComplex

variable {C : Type w} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C]
    {F M : CochainComplex C ℤ} (α : F ⟶ M) {n : ℤ} {P : C}
    (β : P ⟶ (mappingCone α).X (n - 1))

/-- The new differential is minus the component of the cone cycle in `Fⁿ`. -/
def newDifferential : P ⟶ F.X n :=
  -β ≫ (mappingCone.fst α).1.v (n - 1) n (by lia)

/-- The new component of the comparison map is the component in `Mⁿ⁻¹`. -/
def newComponent : P ⟶ M.X (n - 1) :=
  β ≫ (mappingCone.snd α).v (n - 1) (n - 1) (add_zero _)

variable (hβ : β ≫ (mappingCone α).d (n - 1) n = 0)

/-- Closedness of `β` gives the new differential-square identity. -/
theorem newDifferential_comp_d (hβ : β ≫ (mappingCone α).d (n - 1) n = 0) :
    newDifferential α β ≫ F.d n (n + 1) = 0 := by
  have h := congrArg (fun t => t ≫ (mappingCone.fst α).1.v n (n + 1) rfl) hβ
  rw [CategoryTheory.Category.assoc, mappingCone.d_fst_v α (n - 1) n (n + 1)
    (by lia) rfl] at h
  simpa [newDifferential] using h

/-- The other component of the same closedness equation is the new chain-map square. -/
theorem newComponent_comp_d (hβ : β ≫ (mappingCone α).d (n - 1) n = 0) :
    newComponent α β ≫ M.d (n - 1) n = newDifferential α β ≫ α.f n := by
  have h := congrArg (fun t => t ≫ (mappingCone.snd α).v n n (add_zero _)) hβ
  rw [CategoryTheory.Category.assoc, mappingCone.d_snd_v α (n - 1) n (by lia)] at h
  simp only [Preadditive.comp_add, zero_comp] at h
  simpa [newComponent, newDifferential] using eq_neg_of_add_eq_zero_right h

variable [HasZeroObject C]

/-- The attaching map from the new module placed in degree `n`. -/
def attachingMap : (singleFunctor C n).obj P ⟶ F :=
  Cocycle.homOf (Cocycle.fromSingleMk (newDifferential α β) (add_zero n)
    (n + 1) rfl (newDifferential_comp_d α β hβ))

/-- The explicit nullhomotopy that extends the comparison map across the attachment. -/
theorem attachingMap_nullhomotopy :
    δ (-1) 0 (Cochain.fromSingleMk (newComponent α β) (by lia : n + (-1) = n - 1)) =
      Cochain.ofHom (attachingMap α β hβ ≫ α) := by
  rw [Cochain.δ_fromSingleMk _ _ _ n (add_zero n), newComponent_comp_d α β hβ,
    Cochain.fromSingleMk_postcomp, Cochain.ofHom_comp]
  simp [attachingMap, Cocycle.fromSingleMk]

/-- Attach the new term in degree `n - 1`; its differential is the explicit mapping-cone
differential. -/
def complex : CochainComplex C ℤ := mappingCone (attachingMap α β hβ)

/-- Inclusion of the existing part of the approximation. -/
def inclusion : F ⟶ complex α β hβ := mappingCone.inr (attachingMap α β hβ)

/-- The comparison map on the enlarged approximation. -/
def comparison : complex α β hβ ⟶ M :=
  mappingCone.desc (attachingMap α β hβ)
    (Cochain.fromSingleMk (newComponent α β) (by lia : n + (-1) = n - 1))
    α (attachingMap_nullhomotopy α β hβ)

@[reassoc (attr := simp)]
theorem inclusion_comparison : inclusion α β hβ ≫ comparison α β hβ = α :=
  mappingCone.inr_desc _ _ _ _

/-- Away from the new degree, the inclusion has the explicit second projection as inverse. -/
def termIso (i : ℤ) (hi : i ≠ n - 1) : F.X i ≅ (complex α β hβ).X i where
  hom := (inclusion α β hβ).f i
  inv := homotopyCofiber.sndX (attachingMap α β hβ) i
  hom_inv_id := homotopyCofiber.inrX_sndX _ _
  inv_hom_id := by
    apply homotopyCofiber.ext_to_X (attachingMap α β hβ) i (i + 1) rfl
    · have hz := isZero_single_obj_X (ComplexShape.up ℤ) n P (i + 1) (by lia)
      exact hz.eq_of_tgt _ _
    · simp [inclusion, mappingCone.inr, CategoryTheory.Category.assoc]

/-- Inclusion of the supplied term into the attachment, without a vanishing assumption
on the old complex. -/
def newTermι : P ⟶ (complex α β hβ).X (n - 1) :=
  (singleObjXSelf (ComplexShape.up ℤ) n P).inv ≫
    (mappingCone.inl (attachingMap α β hβ)).v n (n - 1) (by lia)

@[reassoc]
theorem newTermι_d :
    newTermι α β hβ ≫ (complex α β hβ).d (n - 1) n =
      newDifferential α β ≫ (inclusion α β hβ).f n := by
  change ((singleObjXSelf (ComplexShape.up ℤ) n P).inv ≫
      (mappingCone.inl (attachingMap α β hβ)).v n (n - 1) (by lia)) ≫
      (mappingCone (attachingMap α β hβ)).d (n - 1) n = _
  rw [Category.assoc,
    mappingCone.inl_v_d (attachingMap α β hβ) n (n - 1) (n + 1) (by lia) (by lia)]
  simp [attachingMap, inclusion, Cocycle.homOf, Cocycle.fromSingleMk]

@[reassoc]
theorem newTermι_comparison :
    newTermι α β hβ ≫ (comparison α β hβ).f (n - 1) = newComponent α β := by
  simp [newTermι, comparison, Category.assoc]

/-- If the old approximation is zero in the new degree, the new term is precisely `P`.
Both maps are explicit cone projections/inclusions. -/
def newTermIso (hF : IsZero (F.X (n - 1))) : (complex α β hβ).X (n - 1) ≅ P where
  hom := homotopyCofiber.fstX (attachingMap α β hβ) (n - 1) n (by change n - 1 + 1 = n; lia) ≫
    (singleObjXSelf (ComplexShape.up ℤ) n P).hom
  inv := (singleObjXSelf (ComplexShape.up ℤ) n P).inv ≫
    homotopyCofiber.inlX (attachingMap α β hβ) n (n - 1) (by change n - 1 + 1 = n; lia)
  hom_inv_id := by
    apply homotopyCofiber.ext_to_X (attachingMap α β hβ) (n - 1) n (by change n - 1 + 1 = n; lia)
    · simp [CategoryTheory.Category.assoc]
    · exact hF.eq_of_tgt _ _
  inv_hom_id := by simp [CategoryTheory.Category.assoc]

/-- The differential on the attached term is the prescribed negative cone projection. -/
@[reassoc]
theorem newTermIso_inv_d (hF : IsZero (F.X (n - 1))) :
    (newTermIso α β hβ hF).inv ≫ (complex α β hβ).d (n - 1) n =
      newDifferential α β ≫ (inclusion α β hβ).f n := by
  change ((singleObjXSelf (ComplexShape.up ℤ) n P).inv ≫
      (mappingCone.inl (attachingMap α β hβ)).v n (n - 1) (by lia)) ≫
      (mappingCone (attachingMap α β hβ)).d (n - 1) n = _
  rw [CategoryTheory.Category.assoc,
    mappingCone.inl_v_d (attachingMap α β hβ) n (n - 1) (n + 1) (by lia) (by lia)]
  simp [attachingMap, inclusion, Cocycle.homOf, Cocycle.fromSingleMk]

/-- The comparison on the attached term is the prescribed other cone projection. -/
@[reassoc]
theorem newTermIso_inv_comparison (hF : IsZero (F.X (n - 1))) :
    (newTermIso α β hβ hF).inv ≫ (comparison α β hβ).f (n - 1) =
      newComponent α β := by
  change ((singleObjXSelf (ComplexShape.up ℤ) n P).inv ≫
      (mappingCone.inl (attachingMap α β hβ)).v n (n - 1) (by lia)) ≫
      (comparison α β hβ).f (n - 1) = _
  simp [comparison, CategoryTheory.Category.assoc]

/-- A single attachment preserves any termwise property invariant under isomorphism,
provided that both the supplied new term and the old terms have that property. -/
theorem termsIn (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    (hP : Q P) (hF : ∀ i, Q (F.X i)) (hzero : IsZero (F.X (n - 1))) :
    ∀ i, Q ((complex α β hβ).X i) := by
  intro i
  by_cases hi : i = n - 1
  · subst i
    exact Q.prop_of_iso (newTermIso α β hβ hzero).symm hP
  · exact Q.prop_of_iso (termIso α β hβ i hi) (hF i)

/-- Attaching below the upper bound preserves that bound. -/
theorem isStrictlyLE (b : ℤ) (hb : n - 1 ≤ b) [F.IsStrictlyLE b] :
    (complex α β hβ).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (CochainComplex.isZero_of_isStrictlyLE F b i).of_iso
    (termIso α β hβ i (by lia)).symm

/-- In particular, a single attachment preserves bounded-aboveness. -/
theorem boundedAbove (hF : CochainComplex.minus C F) :
    CochainComplex.minus C (complex α β hβ) := by
  obtain ⟨b, hb⟩ := hF
  letI := hb
  letI := F.isStrictlyLE_of_le b (max b (n - 1)) (le_max_left _ _)
  exact ⟨max b (n - 1), isStrictlyLE α β hβ _ (le_max_right _ _)⟩

/-- No terms below the new degree are introduced. -/
theorem isStrictlyGE [F.IsStrictlyGE n] : (complex α β hβ).IsStrictlyGE (n - 1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (mappingCone.isZero_X_iff (attachingMap α β hβ) i).2
  exact ⟨isZero_single_obj_X (ComplexShape.up ℤ) n P (i + 1) (by lia),
    CochainComplex.isZero_of_isStrictlyGE F n i⟩

/-- Above degree `n`, the inclusion induces an isomorphism in homology. -/
theorem quasiIsoAt_inclusion [CategoryWithHomology C] (i : ℤ) (hi : n < i) :
    QuasiIsoAt (inclusion α β hβ) i := by
  have h (k : ℤ) (hk : k ≠ n - 1) : IsIso ((inclusion α β hβ).f k) :=
    (termIso α β hβ k hk).isIso_hom
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  let τ := (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ)
    (i - 1) i (i + 1)).map (inclusion α β hβ)
  haveI : IsIso τ.τ₁ := by
    change IsIso ((inclusion α β hβ).f (i - 1))
    exact h _ (by lia)
  haveI : IsIso τ.τ₂ := by
    change IsIso ((inclusion α β hβ).f i)
    exact h _ (by lia)
  haveI : IsIso τ.τ₃ := by
    change IsIso ((inclusion α β hβ).f (i + 1))
    exact h _ (by lia)
  change ShortComplex.QuasiIso τ
  haveI := ShortComplex.isIso_of_isIso τ
  infer_instance

/-- The comparison therefore retains every already established high-degree homology
isomorphism. -/
theorem quasiIsoAt_comparison [CategoryWithHomology C] (i : ℤ) (hi : n < i)
    [QuasiIsoAt α i] :
    QuasiIsoAt (comparison α β hβ) i := by
  letI := quasiIsoAt_inclusion α β hβ i hi
  haveI : QuasiIsoAt
      (inclusion α β hβ ≫ comparison α β hβ) i := by
    rw [inclusion_comparison]
    infer_instance
  exact quasiIsoAt_of_comp_left (inclusion α β hβ) (comparison α β hβ) i

/-- The same high-degree comparison holds after an exact additive functor, in particular
after localization.  The old comparison is only assumed to be a quasi-isomorphism locally. -/
theorem quasiIsoAt_map_comparison [CategoryWithHomology C]
    {D : Type*} [Category D] [Preadditive D] [CategoryWithHomology D]
    (T : C ⥤ D) [T.Additive] [T.PreservesHomology]
    (i : ℤ) (hi : n < i)
    [QuasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map α) i] :
    QuasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (comparison α β hβ)) i := by
  letI := quasiIsoAt_inclusion α β hβ i hi
  haveI : QuasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (inclusion α β hβ)) i := inferInstance
  haveI : QuasiIsoAt
      (((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (inclusion α β hβ)) ≫
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (comparison α β hβ))) i := by
    rw [← Functor.map_comp, inclusion_comparison]
    infer_instance
  exact quasiIsoAt_of_comp_left
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (inclusion α β hβ))
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (comparison α β hβ)) i

end ExtensionStep

namespace ExtensionStep

/-- Clearing a denominator and then annihilating the error of closedness produces an
actual global cycle.  This is the cycle-lifting part of the denominator-clearing step in
08EE, stated for an arbitrary multiplicative set.  No finiteness or Noetherian hypothesis
is needed for this step. -/
theorem exists_cycle_multiple
    {R : Type*} [CommSemiring R] (S : Submonoid R)
    {A B A' B' : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid A'] [AddCommMonoid B']
    [Module R A] [Module R B] [Module R A'] [Module R B']
    (lA : A →ₗ[R] A') (lB : B →ₗ[R] B')
    [IsLocalizedModule S lA] [IsLocalizedModule S lB]
    (d : A →ₗ[R] B) (d' : A' →ₗ[R] B')
    (comm : d'.comp lA = lB.comp d) (z : A') (hz : d' z = 0) :
    ∃ (x : A) (s : S), d x = 0 ∧ s • z = lA x := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S lA z
  have hx : lB (d x) = 0 := by
    calc
      lB (d x) = d' (lA x) := (LinearMap.congr_fun comm x).symm
      _ = d' (s • z) := by rw [hs]
      _ = 0 := by simp [Submonoid.smul_def, hz]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S lB).1 hx
  refine ⟨t • x, t * s, ?_, ?_⟩
  · simpa [Submonoid.smul_def] using ht
  · simpa [Submonoid.smul_def, mul_smul] using congrArg (fun y => t • y) hs

end ExtensionStep


namespace FiniteFreeStep

-- This finite cover is the only use of the geometric hypotheses in the algebraic step.
/-- A quasi-compact open immersion into an affine scheme has image a finite union of
principal opens.  The empty image is allowed. -/
theorem exists_finite_basicOpen_cover {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] :
    ∃ s : Set Γ(X, ⊤), s.Finite ∧ Set.range j = ⋃ f ∈ s, (X.basicOpen f : Set X) := by
  letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  exact isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen.mp
    ⟨isCompact_range j.continuous, j.isOpenEmbedding.isOpen_range⟩

/-! The clearing-denominators step of 08EE.  These statements concern arbitrary modules:
no finiteness of the ring, of the complex terms, or of the module of cycles is needed. -/

section Localization

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- A localized cycle has a multiple by a denominator which lifts to an actual cycle.
The second denominator kills the differential of the first lift; merely lifting the
element does not suffice. -/
theorem exists_cycle_lift (S : Submonoid R)
    (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    [IsLocalizedModule S f] [IsLocalizedModule S g]
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (comm : d'.comp f = g.comp d) (y : M') (hy : d' y = 0) :
    ∃ (x : M) (s : S), d x = 0 ∧ f x = (s : R) • y := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S f y
  have hdx : g (d x) = g 0 := by
    calc
      g (d x) = d' (f x) := (LinearMap.congr_fun comm x).symm
      _ = 0 := by rw [← hs]; simp [Submonoid.smul_def, hy]
      _ = g 0 := (map_zero g).symm
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) hdx
  refine ⟨(t : R) • x, t * s, ?_, ?_⟩
  · simpa only [map_smul, Submonoid.smul_def, smul_zero] using ht
  · simp only [map_smul, ← hs, Submonoid.smul_def, Submonoid.coe_mul, mul_smul]

/-- On a principal open the denominator in `exists_cycle_lift` is a power of its defining
function, with no regularity assumption on that function. -/
theorem exists_cycle_lift_away (r : R)
    (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    [IsLocalizedModule.Away r f] [IsLocalizedModule.Away r g]
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (comm : d'.comp f = g.comp d) (y : M') (hy : d' y = 0) :
    ∃ (n : ℕ) (x : M), d x = 0 ∧ f x = r ^ n • y := by
  obtain ⟨x, ⟨_, n, rfl⟩, hx, hs⟩ := exists_cycle_lift (Submonoid.powers r) f g d d' comm y hy
  exact ⟨n, x, hx, hs⟩

end Localization

section LocalizedCycles

variable {R A M N M' N' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']
  (f : M →ₗ[R] M') (g : N →ₗ[R] N')
  (d : M →ₗ[R] N) (d' : M' →ₗ[A] N')
  (comm : (d'.restrictScalars R).comp f = g.comp d)

/-- The map on cycles induced by a commuting square of differentials. -/
def localizeCycles : LinearMap.ker d →ₗ[R] LinearMap.ker d' where
  toFun x := ⟨f x, by
    change d' (f x) = 0
    have h := LinearMap.congr_fun comm (x : M)
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.mem_ker.mp x.property, map_zero] using h⟩
  map_add' x y := Subtype.ext (map_add f (x : M) (y : M))
  map_smul' r x := Subtype.ext (map_smul f r (x : M))

@[simp]
theorem localizeCycles_coe (x : LinearMap.ker d) :
    (localizeCycles f g d d' comm x : M') = f x := rfl

/-- Finite generators of a quotient of localized cycles can be replaced by finitely many
global cycles.  In 08EE the quotient is the cohomology of the localized cone.  This is the
clearing-denominators argument, including the extra denominator needed to obtain cycles. -/
theorem exists_finite_cycles (S : Submonoid R) [IsLocalization S A]
    [IsLocalizedModule S f] [IsLocalizedModule S g]
    {H : Type*} [AddCommGroup H] [Module A H] [Module.Finite A H]
    (q : LinearMap.ker d' →ₗ[A] H) (hq : Function.Surjective q) :
    ∃ (n : ℕ) (x : Fin n → LinearMap.ker d),
      Submodule.span A (Set.range (fun i => q (localizeCycles f g d d' comm (x i)))) =
        ⊤ := by
  classical
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := A) (M := H)
  choose y hy using fun i : Fin n => hq (z i)
  have lifts (i : Fin n) : ∃ (x : LinearMap.ker d) (s : S),
      localizeCycles f g d d' comm x = algebraMap R A (s : R) • y i := by
    obtain ⟨x, s, hx, hs⟩ := exists_cycle_lift S f g d (d'.restrictScalars R)
      comm (y i) (y i).property
    refine ⟨⟨x, hx⟩, s, ?_⟩
    apply Subtype.ext
    change f x = algebraMap R A (s : R) • (y i : M')
    simpa only [algebraMap_smul] using hs
  choose x s hs using lifts
  refine ⟨n, x, top_unique ?_⟩
  rw [← hz]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hi : algebraMap R A (s i : R) • z i ∈
      Submodule.span A (Set.range (fun i => q (localizeCycles f g d d' comm (x i)))) := by
    rw [← hy i, ← map_smul, ← hs i]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units A (s i))).mp hi

/-- The local cohomology linear combination is the scalar extension of the specified
global cycle combination.  This anchors the local maps to the chosen global cycles. -/
theorem localizedCombination_algebraMap
    {H : Type*} [AddCommGroup H] [Module A H]
    (q : LinearMap.ker d' →ₗ[A] H) {n : ℕ} (x : Fin n → LinearMap.ker d)
    (a : Fin n → R) :
    (LinearEquiv.piRing A H (Fin n) A).symm
        (fun i => q (localizeCycles f g d d' comm (x i)))
        (fun i => algebraMap R A (a i)) =
      q (localizeCycles f g d d' comm
        ((LinearEquiv.piRing R (LinearMap.ker d) (Fin n) R).symm x a)) := by
  simp only [LinearEquiv.piRing_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← algebraMap_smul A (a i), map_smul]

end LocalizedCycles

/-- The finite families of global cycles obtained on each member of a finite principal-open
cover can be concatenated into one finite family.  Here `p i` is the cycle-to-cohomology map
on the `i`th open, as in `exists_finite_cycles`. -/
theorem exists_common_finite_cycles {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (d : M →ₗ[R] N) {ι : Type*} [Finite ι]
    (A H : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module (A i) (H i)]
    (p : ∀ i, LinearMap.ker d → H i)
    (h : ∀ i, ∃ (n : ℕ) (x : Fin n → LinearMap.ker d),
      Submodule.span (A i) (Set.range (fun k => p i (x k))) = ⊤) :
    ∃ (n : ℕ) (x : Fin n → LinearMap.ker d),
      ∀ i, Submodule.span (A i) (Set.range (fun k => p i (x k))) = ⊤ := by
  classical
  letI := Fintype.ofFinite ι
  choose n x hx using h
  let e := Fintype.equivFin (Σ i, Fin (n i))
  refine ⟨_, fun k => x (e.symm k).1 (e.symm k).2, fun i => top_unique ?_⟩
  rw [← hx i]
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨e ⟨i, k⟩, congrArg (fun t : Σ i, Fin (n i) => p i (x t.1 t.2))
    (e.symm_apply_apply ⟨i, k⟩)⟩

section Combination

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The finite-free map determined by a finite family of cycles, with no choice of a basis
or of lifts: it sends a coefficient vector to its linear combination of the given cycles. -/
def cycleCombination (d : M →ₗ[R] N) {n : ℕ} (x : Fin n → LinearMap.ker d) :
    (Fin n → R) →ₗ[R] M :=
  (LinearMap.ker d).subtype.comp ((LinearEquiv.piRing R (LinearMap.ker d) (Fin n) R).symm x)

@[simp]
theorem cycleCombination_apply (d : M →ₗ[R] N) {n : ℕ}
    (x : Fin n → LinearMap.ker d) (a : Fin n → R) :
    cycleCombination d x a = ∑ i, a i • (x i : M) := by
  simp [cycleCombination, LinearEquiv.piRing_symm_apply]

/-- A spanning finite family gives a surjection from the standard finite free module.
The map is its specified linear combination, rather than a section of an epimorphism. -/
theorem linearCombination_surjective {H : Type*} [AddCommGroup H] [Module R H]
    {n : ℕ} (z : Fin n → H) (hz : Submodule.span R (Set.range z) = ⊤) :
    Function.Surjective ((LinearEquiv.piRing R H (Fin n) R).symm z) := by
  classical
  let β := (LinearEquiv.piRing R H (Fin n) R).symm z
  have hspan : Submodule.span R (Set.range z) ≤ LinearMap.range β := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [β, LinearEquiv.piRing_symm_apply]
  rw [hz] at hspan
  exact LinearMap.range_eq_top.mp (top_unique hspan)

/-- The new differential lands in the kernel of the old one.  This proves the new
square-zero identity in the descending construction. -/
theorem d_comp_cycleCombination (d : M →ₗ[R] N) {n : ℕ}
    (x : Fin n → LinearMap.ker d) : d.comp (cycleCombination d x) = 0 := by
  ext a
  simp [cycleCombination_apply, LinearMap.mem_ker.mp (x _).property]

/-- If the classes of the chosen cycles generate cycles modulo boundaries, every cycle
is a linear combination of them modulo boundaries.  No section of the quotient is chosen. -/
theorem cycleCombination_mod_boundaries (d : M →ₗ[R] N)
    (B : Submodule R (LinearMap.ker d)) {n : ℕ} (x : Fin n → LinearMap.ker d)
    (hx : Submodule.span R (Set.range (fun i => B.mkQ (x i))) = ⊤)
    (y : LinearMap.ker d) :
    ∃ a : Fin n → R,
      y - (LinearEquiv.piRing R (LinearMap.ker d) (Fin n) R).symm x a ∈ B := by
  classical
  let β := (LinearEquiv.piRing R (LinearMap.ker d) (Fin n) R).symm x
  have hspan : Submodule.span R (Set.range (fun i => B.mkQ (x i))) ≤
      LinearMap.range (B.mkQ.comp β) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [β, LinearEquiv.piRing_symm_apply]
  rw [hx] at hspan
  obtain ⟨a, ha⟩ := LinearMap.range_eq_top.mp (top_unique hspan) (B.mkQ y)
  refine ⟨a, ?_⟩
  rw [← Submodule.ker_mkQ B, LinearMap.mem_ker]
  change B.mkQ (y - β a) = 0
  rw [map_sub, show B.mkQ (β a) = B.mkQ y from ha, sub_self]

end Combination

section ConeStep

variable {R M₀ M₁ F₀ F₁ : Type*} [CommRing R]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup F₀] [Module R F₀] [AddCommGroup F₁] [Module R F₁]
  (dM : M₀ →ₗ[R] M₁) (α : F₀ →ₗ[R] M₁) (dF : F₀ →ₗ[R] F₁)

/-- The cone differential in one degree, in the order `Mⁱ × Fⁱ⁺¹` used by 08EE. -/
def coneStepDifferential : M₀ × F₀ →ₗ[R] M₁ × F₁ :=
  ((dM.comp (LinearMap.fst R M₀ F₀)) + α.comp (LinearMap.snd R M₀ F₀)).prod
    (-(dF.comp (LinearMap.snd R M₀ F₀)))

@[simp]
theorem coneStepDifferential_apply (m : M₀) (v : F₀) :
    coneStepDifferential dM α dF (m, v) = (dM m + α v, -dF v) := rfl

/-- The new component of the approximation map is the first projection of the cone cycles. -/
def nextComponent {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)) :
    (Fin n → R) →ₗ[R] M₀ :=
  (LinearMap.fst R M₀ F₀).comp (cycleCombination (coneStepDifferential dM α dF) x)

@[simp]
theorem nextComponent_apply {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)) (a : Fin n → R) :
    nextComponent dM α dF x a =
      (cycleCombination (coneStepDifferential dM α dF) x a).1 := rfl

/-- The new differential is the negative of the second projection of the cone cycles. -/
def nextDifferential {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)) :
    (Fin n → R) →ₗ[R] F₀ :=
  -((LinearMap.snd R M₀ F₀).comp (cycleCombination (coneStepDifferential dM α dF) x))

@[simp]
theorem nextDifferential_apply {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)) (a : Fin n → R) :
    nextDifferential dM α dF x a =
      -(cycleCombination (coneStepDifferential dM α dF) x a).2 := rfl

/-- The second component of the cone-cycle equation proves the new square-zero identity. -/
theorem nextDifferential_square_zero {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)) :
    dF.comp (nextDifferential dM α dF x) = 0 := by
  apply LinearMap.ext
  intro a
  have h := congrArg Prod.snd (LinearMap.congr_fun
    (d_comp_cycleCombination (coneStepDifferential dM α dF) x) a)
  change -(dF ((cycleCombination (coneStepDifferential dM α dF) x a).2)) = 0 at h
  change dF (-((cycleCombination (coneStepDifferential dM α dF) x a).2)) = 0
  rwa [map_neg]

/-- The first component of the cone-cycle equation proves that the new square commutes. -/
theorem nextComponent_comm {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)) :
    dM.comp (nextComponent dM α dF x) = α.comp (nextDifferential dM α dF x) := by
  apply LinearMap.ext
  intro a
  have h := congrArg Prod.fst (LinearMap.congr_fun
    (d_comp_cycleCombination (coneStepDifferential dM α dF) x) a)
  change dM ((cycleCombination (coneStepDifferential dM α dF) x a).1) +
    α ((cycleCombination (coneStepDifferential dM α dF) x a).2) = 0 at h
  change dM ((cycleCombination (coneStepDifferential dM α dF) x a).1) =
    α (-((cycleCombination (coneStepDifferential dM α dF) x a).2))
  rw [map_neg]
  exact eq_neg_iff_add_eq_zero.mpr h

/-- At the old bottom degree the only cone boundaries come from `M` and have zero
`F` component.  This is their explicit map into cone cycles. -/
def coneBoundaryCycles {L : Type*} [AddCommGroup L] [Module R L]
    (b : L →ₗ[R] M₀) (hb : dM.comp b = 0) :
    L →ₗ[R] LinearMap.ker (coneStepDifferential dM α dF) where
  toFun w := ⟨(b w, 0), by
    change (dM (b w) + α 0, -(dF 0)) = (0, 0)
    have hw : dM (b w) = 0 := LinearMap.congr_fun hb w
    simp [hw]⟩
  map_add' w v := Subtype.ext (by simp)
  map_smul' r w := Subtype.ext (by simp)

@[simp]
theorem coneBoundaryCycles_coe {L : Type*} [AddCommGroup L] [Module R L]
    (b : L →ₗ[R] M₀) (hb : dM.comp b = 0) (w : L) :
    (coneBoundaryCycles dM α dF b hb w : M₀ × F₀) = (b w, 0) := rfl

/-- Generation of cone cohomology gives actual expressions as a sum of the chosen
cycles and a cone boundary.  The quotient and boundary map are explicit. -/
theorem coneStep_generation {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF))
    {L : Type*} [AddCommGroup L] [Module R L] (b : L →ₗ[R] M₀)
    (hb : dM.comp b = 0)
    (hx : Submodule.span R (Set.range (fun i =>
      (LinearMap.range (coneBoundaryCycles dM α dF b hb)).mkQ (x i))) = ⊤)
    (y : LinearMap.ker (coneStepDifferential dM α dF)) :
    ∃ (a : Fin n → R) (w : L), (y : M₀ × F₀) =
      cycleCombination (coneStepDifferential dM α dF) x a + (b w, 0) := by
  obtain ⟨a, ha⟩ := cycleCombination_mod_boundaries (coneStepDifferential dM α dF)
    (LinearMap.range (coneBoundaryCycles dM α dF b hb)) x hx y
  obtain ⟨w, hw⟩ := ha
  have h := congrArg (fun z : LinearMap.ker (coneStepDifferential dM α dF) =>
    (z : M₀ × F₀)) hw
  change (b w, 0) = (y : M₀ × F₀) -
    cycleCombination (coneStepDifferential dM α dF) x a at h
  exact ⟨a, w, by simpa only [add_comm] using (sub_eq_iff_eq_add.mp h.symm)⟩

/-- The cycle-and-boundary criterion for injectivity on cohomology in the old bottom
degree.  Apply this after localization, where the cone cycles generate modulo boundaries.
The old complex has no term below `F₀`, so the cone boundaries have zero second component. -/
theorem nextStep_injective_on_cohomology {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF))
    {L : Type*} [AddCommGroup L] [Module R L] (b : L →ₗ[R] M₀)
    (hb : dM.comp b = 0)
    (hx : Submodule.span R (Set.range (fun i =>
      (LinearMap.range (coneBoundaryCycles dM α dF b hb)).mkQ (x i))) = ⊤)
    (z : F₀) (hz : dF z = 0) (hα : ∃ m, α z = dM m) :
    ∃ a, nextDifferential dM α dF x a = z := by
  obtain ⟨m, hm⟩ := hα
  let y : LinearMap.ker (coneStepDifferential dM α dF) := ⟨(-m, z), by
    change (dM (-m) + α z, -(dF z)) = (0, 0)
    simp [hm, hz]⟩
  obtain ⟨a, w, ha⟩ := coneStep_generation dM α dF x b hb hx y
  have h₂ := congrArg Prod.snd ha
  change z = (cycleCombination (coneStepDifferential dM α dF) x a).2 + 0 at h₂
  refine ⟨-a, ?_⟩
  change -(cycleCombination (coneStepDifferential dM α dF) x (-a)).2 = z
  rw [map_neg]
  change -(-(cycleCombination (coneStepDifferential dM α dF) x a).2) = z
  simpa only [neg_neg, add_zero] using h₂.symm

/-- The cycle-and-boundary criterion for surjectivity on cohomology in the newly added
degree.  Together with `nextStep_injective_on_cohomology`, this gives the two changing
degrees of the descending approximation step. -/
theorem nextStep_surjective_on_cohomology {n : ℕ}
    (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF))
    {L : Type*} [AddCommGroup L] [Module R L] (b : L →ₗ[R] M₀)
    (hb : dM.comp b = 0)
    (hx : Submodule.span R (Set.range (fun i =>
      (LinearMap.range (coneBoundaryCycles dM α dF b hb)).mkQ (x i))) = ⊤)
    (z : M₀) (hz : dM z = 0) :
    ∃ (a : Fin n → R) (w : L), nextDifferential dM α dF x a = 0 ∧
      z = nextComponent dM α dF x a + b w := by
  let y : LinearMap.ker (coneStepDifferential dM α dF) := ⟨(z, 0), by
    change (dM z + α 0, -(dF 0)) = (0, 0)
    simp [hz]⟩
  obtain ⟨a, w, ha⟩ := coneStep_generation dM α dF x b hb hx y
  have h₂ := congrArg Prod.snd ha
  change 0 = (cycleCombination (coneStepDifferential dM α dF) x a).2 + 0 at h₂
  refine ⟨a, w, ?_, ?_⟩
  · change -(cycleCombination (coneStepDifferential dM α dF) x a).2 = 0
    simpa only [add_zero, neg_eq_zero] using h₂.symm
  · exact congrArg Prod.fst ha

end ConeStep

section FiniteCoverStep

variable {R M₀ M₁ F₀ F₁ : Type*} [CommRing R]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup F₀] [Module R F₀] [AddCommGroup F₁] [Module R F₁]

/-- One simultaneous step of 08EE on a finite cover.  Clear denominators for the
generators of every local cone-cohomology quotient, combine the global cycles, and use
their projections as the new component and differential.  The local maps are the specified
linear combinations of these cycles, and are surjective from finite free localized modules.

This constructs a step from the given local cone and quotient data.  It does not assume
that the ambient complex has finitely generated terms or that the ring is Noetherian. -/
theorem exists_finiteFree_cone_step
    (dM : M₀ →ₗ[R] M₁) (α : F₀ →ₗ[R] M₁) (dF : F₀ →ₗ[R] F₁)
    {ι : Type*} [Finite ι] (S : ι → Submonoid R)
    (A C D H : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, IsLocalization (S i) (A i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ i, Module (A i) (C i)] [∀ i, IsScalarTower R (A i) (C i)]
    [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
    [∀ i, Module (A i) (D i)] [∀ i, IsScalarTower R (A i) (D i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module (A i) (H i)]
    [∀ i, Module.Finite (A i) (H i)]
    (f : ∀ i, M₀ × F₀ →ₗ[R] C i) (g : ∀ i, M₁ × F₁ →ₗ[R] D i)
    [∀ i, IsLocalizedModule (S i) (f i)] [∀ i, IsLocalizedModule (S i) (g i)]
    (δ : ∀ i, C i →ₗ[A i] D i)
    (comm : ∀ i, ((δ i).restrictScalars R).comp (f i) =
      (g i).comp (coneStepDifferential dM α dF))
    (q : ∀ i, LinearMap.ker (δ i) →ₗ[A i] H i)
    (hq : ∀ i, Function.Surjective (q i)) :
    ∃ (n : ℕ) (x : Fin n → LinearMap.ker (coneStepDifferential dM α dF)),
      dF.comp (nextDifferential dM α dF x) = 0 ∧
      dM.comp (nextComponent dM α dF x) = α.comp (nextDifferential dM α dF x) ∧
      ∀ i, Function.Surjective
        ((LinearEquiv.piRing (A i) (H i) (Fin n) (A i)).symm
          (fun k => q i (localizeCycles (f i) (g i)
            (coneStepDifferential dM α dF) (δ i) (comm i) (x k)))) := by
  have each (i : ι) := exists_finite_cycles (f i) (g i)
    (coneStepDifferential dM α dF) (δ i) (comm i) (S i) (q i) (hq i)
  obtain ⟨n, x, hx⟩ := exists_common_finite_cycles (coneStepDifferential dM α dF) A H
    (fun i z => q i (localizeCycles (f i) (g i)
      (coneStepDifferential dM α dF) (δ i) (comm i) z)) each
  exact ⟨n, x, nextDifferential_square_zero dM α dF x,
    nextComponent_comm dM α dF x, fun i => linearCombination_surjective _ (hx i)⟩

end FiniteCoverStep

end FiniteFreeStep

namespace ExtensionStep

open HomologicalComplex CochainComplex CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R]

/-- The canonical degreewise localization of a complex. -/
abbrev localizedComplex (S : Submonoid R) (K : CochainComplex (ModuleCat R) ℤ) :
    CochainComplex (ModuleCat (Localization S)) ℤ :=
  ((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

local instance (S : Submonoid R) (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ) :
    Module R ((localizedComplex S K).X k) :=
  inferInstanceAs (Module R ((K.X k).localizedModule S))

local instance (S : Submonoid R) (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ) :
    IsScalarTower R (Localization S) ((localizedComplex S K).X k) :=
  inferInstanceAs (IsScalarTower R (Localization S) ((K.X k).localizedModule S))

/-- The quotient sending an actual kernel cycle to its homology class.  The two
isomorphisms are the proved kernel realizations of mathlib's cycles object. -/
def cycleClass (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ) :
    LinearMap.ker (K.d k (k + 1)).hom →ₗ[R] K.homology k :=
  ((K.sc' (k - 1) k (k + 1)).moduleCatCyclesIso.inv ≫
    (K.cyclesIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).inv ≫ K.homologyπ k).hom

theorem cycleClass_surjective (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ) :
    Function.Surjective (cycleClass K k) :=
  (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi
    ((K.sc' (k - 1) k (k + 1)).moduleCatCyclesIso.inv ≫
      (K.cyclesIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).inv ≫ K.homologyπ k))

theorem localized_d_comm (S : Submonoid R) (K : CochainComplex (ModuleCat R) ℤ)
    (k l : ℤ) :
    (((localizedComplex S K).d k l).hom.restrictScalars R).comp
        ((K.X k).localizedModuleMkLinearMap S) =
      ((K.X l).localizedModuleMkLinearMap S).comp (K.d k l).hom := by
  letI := ModuleCat.localizedModule_isLocalizedModule (K.X k) S
  letI := ModuleCat.localizedModule_isLocalizedModule (K.X l) S
  exact IsLocalizedModule.map_comp S ((K.X k).localizedModuleMkLinearMap S)
    ((K.X l).localizedModuleMkLinearMap S) (K.d k l).hom

/-- The actual homology class on a localization of a specified global cycle. -/
def localizedCycleClass (S : Submonoid R) (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ) :
    LinearMap.ker (K.d k (k + 1)).hom → (localizedComplex S K).homology k :=
  fun x => cycleClass (localizedComplex S K) k
    (FiniteFreeStep.localizeCycles
      ((K.X k).localizedModuleMkLinearMap S)
      ((K.X (k + 1)).localizedModuleMkLinearMap S)
      (K.d k (k + 1)).hom ((localizedComplex S K).d k (k + 1)).hom
      (localized_d_comm S K k (k + 1)) x)

/-- The homology morphism induced by localizing a closed map into one term of a
complex.  Its source is the actual localization of the supplied module. -/
def localizedHomologyMap (S : Submonoid R) (K : CochainComplex (ModuleCat R) ℤ)
    (k : ℤ) {P : ModuleCat R} (β : P ⟶ K.X k)
    (hβ : β ≫ K.d k (k + 1) = 0) :
    P.localizedModule S ⟶ (localizedComplex S K).homology k :=
  (localizedComplex S K).liftCycles ((ModuleCat.localizedModuleFunctor S).map β)
    (k + 1) (by simp) (by
      change (ModuleCat.localizedModuleFunctor S).map β ≫
        (ModuleCat.localizedModuleFunctor S).map (K.d k (k + 1)) = 0
      rw [← Functor.map_comp, hβ, Functor.map_zero]) ≫
    (localizedComplex S K).homologyπ k

theorem cycleClass_liftCycles (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    {P : ModuleCat R} (β : P ⟶ K.X k) (hβ : β ≫ K.d k (k + 1) = 0) (a : P) :
    cycleClass K k ⟨β a, congr($(hβ) a)⟩ =
      (K.liftCycles β (k + 1) (by simp) hβ ≫ K.homologyπ k) a := by
  let b : P ⟶ ModuleCat.of R (LinearMap.ker (K.d k (k + 1)).hom) :=
    ModuleCat.ofHom (β.hom.codRestrict _ (fun x => congr($(hβ) x)))
  have hb : b ≫ (K.sc' (k - 1) k (k + 1)).moduleCatCyclesIso.inv ≫
        (K.cyclesIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).inv =
      K.liftCycles β (k + 1) (by simp) hβ := by
    apply (cancel_mono (K.iCycles k)).mp
    simp only [Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles,
      ShortComplex.moduleCatCyclesIso_inv_iCycles, HomologicalComplex.liftCycles_i]
    rfl
  exact congr($(congrArg (fun f => f ≫ K.homologyπ k) hb) a)

/-- The localized map agrees on global elements with the prescribed cycle-class map.
Thus local surjectivity below concerns this beta, rather than an unrelated local map. -/
theorem localizedHomologyMap_mk (S : Submonoid R)
    (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ) {P : ModuleCat R}
    (β : P ⟶ K.X k) (hβ : β ≫ K.d k (k + 1) = 0) (a : P) :
    localizedHomologyMap S K k β hβ (P.localizedModuleMkLinearMap S a) =
      localizedCycleClass S K k ⟨β a, congr($(hβ) a)⟩ := by
  have hβ' : (ModuleCat.localizedModuleFunctor S).map β ≫
      (localizedComplex S K).d k (k + 1) = 0 := by
    change (ModuleCat.localizedModuleFunctor S).map β ≫
      (ModuleCat.localizedModuleFunctor S).map (K.d k (k + 1)) = 0
    rw [← Functor.map_comp, hβ, Functor.map_zero]
  change ((localizedComplex S K).liftCycles ((ModuleCat.localizedModuleFunctor S).map β)
      (k + 1) (by simp) hβ' ≫ (localizedComplex S K).homologyπ k) _ = _
  rw [← cycleClass_liftCycles (localizedComplex S K) k _ hβ']
  unfold localizedCycleClass
  congr 1
  apply Subtype.ext
  letI := ModuleCat.localizedModule_isLocalizedModule P S
  letI := ModuleCat.localizedModule_isLocalizedModule (K.X k) S
  exact IsLocalizedModule.map_apply S (P.localizedModuleMkLinearMap S)
    ((K.X k).localizedModuleMkLinearMap S) β.hom a

/-- A finite collection of local homology groups of a global complex is simultaneously
generated by one closed map from a standard finite free module. -/
theorem exists_finiteFree_closed_lift (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    {ι : Type*} [Finite ι] (S : ι → Submonoid R)
    [∀ i, Module.Finite (Localization (S i)) ((localizedComplex (S i) K).homology k)] :
    ∃ (r : ℕ) (β : ModuleCat.of R (Fin r → R) ⟶ K.X k)
      (hβ : β ≫ K.d k (k + 1) = 0),
      ∀ i, Epi (localizedHomologyMap (S i) K k β hβ) := by
  classical
  have each (i : ι) := FiniteFreeStep.exists_finite_cycles
    ((K.X k).localizedModuleMkLinearMap (S i))
    ((K.X (k + 1)).localizedModuleMkLinearMap (S i))
    (K.d k (k + 1)).hom ((localizedComplex (S i) K).d k (k + 1)).hom
    (localized_d_comm (S i) K k (k + 1)) (S i)
    (cycleClass (localizedComplex (S i) K) k)
    (cycleClass_surjective (localizedComplex (S i) K) k)
  obtain ⟨r, x, hx⟩ := FiniteFreeStep.exists_common_finite_cycles
    (K.d k (k + 1)).hom (fun i => Localization (S i))
    (fun i => (localizedComplex (S i) K).homology k)
    (fun i => localizedCycleClass (S i) K k) each
  let β : ModuleCat.of R (Fin r → R) ⟶ K.X k :=
    ModuleCat.ofHom (FiniteFreeStep.cycleCombination (K.d k (k + 1)).hom x)
  have hβ : β ≫ K.d k (k + 1) = 0 :=
    ModuleCat.hom_ext (FiniteFreeStep.d_comp_cycleCombination (K.d k (k + 1)).hom x)
  refine ⟨r, β, hβ, fun i => (ModuleCat.epi_iff_surjective _).mpr ?_⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hx i]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine ⟨(ModuleCat.of R (Fin r → R)).localizedModuleMkLinearMap (S i)
    (Pi.single j 1), ?_⟩
  rw [localizedHomologyMap_mk]
  congr 1
  apply Subtype.ext
  simp [β, FiniteFreeStep.cycleCombination_apply]

/-- Cycle classes commute with a chain map, on actual kernel elements. -/
theorem cycleClass_naturality {K L : CochainComplex (ModuleCat R) ℤ}
    (f : K ⟶ L) (k : ℤ) (x : LinearMap.ker (K.d k (k + 1)).hom) :
    homologyMap f k (cycleClass K k x) =
      cycleClass L k ⟨f.f k x, by
        change L.d k (k + 1) (f.f k x) = 0
        have h := congr($(f.comm k (k + 1)) (x : K.X k))
        change L.d k (k + 1) (f.f k x) = f.f (k + 1) (K.d k (k + 1) x) at h
        rw [show K.d k (k + 1) x = 0 from x.property, map_zero] at h
        exact h⟩ := by
  let a : ModuleCat.of R (LinearMap.ker (K.d k (k + 1)).hom) ⟶ K.X k :=
    ModuleCat.ofHom (LinearMap.ker (K.d k (k + 1)).hom).subtype
  have ha : a ≫ K.d k (k + 1) = 0 := by ext x; exact x.property
  have hx : cycleClass K k x =
      (K.liftCycles a (k + 1) (by simp) ha ≫ K.homologyπ k) x :=
    cycleClass_liftCycles K k a ha x
  rw [hx]
  have hb : a ≫ f.f k ≫ L.d k (k + 1) = 0 := by
    rw [f.comm, ← Category.assoc, ha, zero_comp]
  have hy := cycleClass_liftCycles L k (a ≫ f.f k) hb x
  change _ = cycleClass L k ⟨(a ≫ f.f k) x, congr($(hb) x)⟩
  rw [hy]
  have h : K.liftCycles a (k + 1) (by simp) ha ≫ cyclesMap f k =
      L.liftCycles (a ≫ f.f k) (k + 1) (by simp) hb := by
    apply (cancel_mono (L.iCycles k)).mp
    simp
  have hh : (K.liftCycles a (k + 1) (by simp) ha ≫ K.homologyπ k) ≫
      homologyMap f k =
        L.liftCycles (a ≫ f.f k) (k + 1) (by simp) hb ≫ L.homologyπ k := by
    rw [Category.assoc, homologyπ_naturality, ← Category.assoc, h]
  exact congr($(hh) x)

/-- Equality of actual cycle classes is precisely equality up to a boundary. -/
theorem cycleClass_eq_iff (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    (x y : LinearMap.ker (K.d k (k + 1)).hom) :
    cycleClass K k x = cycleClass K k y ↔
      ∃ t : K.X (k - 1), K.d (k - 1) k t = (x : K.X k) - y := by
  have he (z : LinearMap.ker (K.d k (k + 1)).hom) :
      K.homologyι k (cycleClass K k z) = K.pOpcycles k z := by
    have h : (ModuleCat.ofHom (cycleClass K k)) ≫ K.homologyι k =
        ModuleCat.ofHom (LinearMap.ker (K.d k (k + 1)).hom).subtype ≫
          K.pOpcycles k := by
      simp [cycleClass, Category.assoc, homology_π_ι]
      rfl
    exact congr($(h) z)
  rw [← (ModuleCat.mono_iff_injective (K.homologyι k)).mp inferInstance |>.eq_iff,
    he, he]
  rw [← (ModuleCat.mono_iff_injective
    (K.opcyclesIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).hom).mp
      inferInstance |>.eq_iff]
  change ((K.pOpcycles k ≫
    (K.opcyclesIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).hom) x) =
      ((K.pOpcycles k ≫
    (K.opcyclesIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).hom) y) ↔ _
  rw [HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom]
  exact ShortComplex.moduleCat_pOpcycles_eq_iff (K.sc' (k - 1) k (k + 1))
    (x : K.X k) (y : K.X k)

/-- A cycle represents zero exactly when it is a boundary. -/
theorem cycleClass_eq_zero_iff (K : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    (x : LinearMap.ker (K.d k (k + 1)).hom) :
    cycleClass K k x = 0 ↔ ∃ t : K.X (k - 1), K.d (k - 1) k t = x := by
  simpa using cycleClass_eq_iff K k x 0

/-- In the truncated induction setup, finite freeness of the supplied term and of
the old complex gives finite freeness of every attached term. -/
theorem isTermwiseFiniteFree {F M : CochainComplex (ModuleCat R) ℤ}
    (α : F ⟶ M) {n : ℤ} {P : ModuleCat R}
    (β : P ⟶ (mappingCone α).X (n - 1))
    (hβ : β ≫ (mappingCone α).d (n - 1) n = 0)
    (hzero : IsZero (F.X (n - 1))) (hF : F.IsTermwiseFiniteFree)
    [Module.Free R P] [Module.Finite R P] :
    (complex α β hβ).IsTermwiseFiniteFree := by
  letI := hF
  refine ⟨fun i => ?_⟩
  by_cases hi : i = n - 1
  · subst i
    exact ⟨Module.Free.of_equiv (newTermIso α β hβ hzero).symm.toLinearEquiv,
      Module.Finite.equiv (newTermIso α β hβ hzero).symm.toLinearEquiv⟩
  · exact ⟨Module.Free.of_equiv (termIso α β hβ i hi).toLinearEquiv,
      Module.Finite.equiv (termIso α β hβ i hi).toLinearEquiv⟩

/-- The two boundary improvements of one attachment, on an arbitrary localization.
Only surjectivity at the old cutoff and generation of the actual localized cone homology
are needed. In particular no finiteness or vanishing assumption on the old terms is used. -/
theorem localized_boundary_comparison {F M : CochainComplex (ModuleCat R) ℤ}
    (α : F ⟶ M) {n : ℤ} {P : ModuleCat R}
    (β : P ⟶ (mappingCone α).X (n - 1))
    (hβ : β ≫ (mappingCone α).d (n - 1) n = 0) (S : Submonoid R)
    (hepi : Epi (homologyMap
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map α) n))
    (hgen : Epi (localizedHomologyMap S (mappingCone α) (n - 1) β
      (by rw [show n - 1 + 1 = n by omega]; exact hβ))) :
    QuasiIsoAt (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (comparison α β hβ)) n ∧
    Epi (homologyMap (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (comparison α β hβ)) (n - 1)) := by
  let T := ModuleCat.localizedModuleFunctor S
  let A := localizedComplex S F
  let B := localizedComplex S M
  let G := localizedComplex S (complex α β hβ)
  let K := localizedComplex S (mappingCone α)
  let a : A ⟶ B := (T.mapHomologicalComplex (ComplexShape.up ℤ)).map α
  let j : A ⟶ G := (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (inclusion α β hβ)
  let g : G ⟶ B := (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (comparison α β hβ)
  let b : P.localizedModule S ⟶ K.X (n - 1) := T.map β
  let s : P.localizedModule S ⟶ G.X (n - 1) := T.map (newTermι α β hβ)
  let u : K.X (n - 1) ⟶ A.X n :=
    T.map ((mappingCone.fst α).1.v (n - 1) n (by omega))
  let v : K.X (n - 1) ⟶ B.X (n - 1) :=
    T.map ((mappingCone.snd α).v (n - 1) (n - 1) (add_zero _))
  let u₀ : K.X (n - 1 - 1) ⟶ A.X (n - 1) :=
    T.map ((mappingCone.fst α).1.v (n - 1 - 1) (n - 1) (by omega))
  let v₀ : K.X (n - 1 - 1) ⟶ B.X (n - 1 - 1) :=
    T.map ((mappingCone.snd α).v (n - 1 - 1) (n - 1 - 1) (add_zero _))
  let l : A.X n ⟶ K.X (n - 1) :=
    T.map ((mappingCone.inl α).v n (n - 1) (by omega))
  let r : B ⟶ K := (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.inr α)
  let l₁ : A.X (n + 1) ⟶ K.X n :=
    T.map ((mappingCone.inl α).v (n + 1) n (by omega))
  have hjg : j ≫ g = a := by
    dsimp [j, g, a]
    rw [← Functor.map_comp, inclusion_comparison]
  have hb : b ≫ K.d (n - 1) (n - 1 + 1) = 0 := by
    change T.map β ≫ T.map ((mappingCone α).d (n - 1) (n - 1 + 1)) = 0
    rw [← T.map_comp, show n - 1 + 1 = n by omega, hβ, T.map_zero]
  have hs : s ≫ G.d (n - 1) n = -(b ≫ u) ≫ j.f n := by
    simpa only [s, b, u, j, G, localizedComplex, newDifferential,
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_d,
      Functor.map_comp, Functor.map_neg, Preadditive.neg_comp] using congrArg T.map (newTermι_d α β hβ)
  have hs_apply (p : P.localizedModule S) :
      G.d (n - 1) n (s p) = -j.f n (u (b p)) := by
    have h := congrArg (fun (f : P.localizedModule S ⟶ G.X n) => f.hom p) hs
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_neg, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg] using h
  have hsg : s ≫ g.f (n - 1) = b ≫ v := by
    simpa only [s, b, v, g, newComponent, Functor.mapHomologicalComplex_map_f,
      Functor.map_comp] using congrArg T.map (newTermι_comparison α β hβ)
  have hlu : l ≫ u = 𝟙 _ := by
    dsimp [l, u]
    rw [← T.map_comp, mappingCone.inl_v_fst_v, T.map_id]
    rfl
  have hlv : l ≫ v = 0 := by
    dsimp [l, v]
    rw [← T.map_comp, mappingCone.inl_v_snd_v, T.map_zero]
  have hru : r.f (n - 1) ≫ u = 0 := by
    dsimp [r, u]
    rw [← T.map_comp, mappingCone.inr_f_fst_v, T.map_zero]
  have hrv : r.f (n - 1) ≫ v = 𝟙 _ := by
    dsimp [r, v]
    rw [← T.map_comp, mappingCone.inr_f_snd_v, T.map_id]
    rfl
  have hdu : K.d (n - 1 - 1) (n - 1) ≫ u = -u₀ ≫ A.d (n - 1) n := by
    simpa only [K, A, localizedComplex, u, u₀, Functor.mapHomologicalComplex_obj_d,
      Functor.map_comp, Functor.map_neg] using congrArg T.map
        (mappingCone.d_fst_v α (n - 1 - 1) (n - 1) n (by omega) (by omega))
  have hdv : K.d (n - 1 - 1) (n - 1) ≫ v =
      u₀ ≫ a.f (n - 1) + v₀ ≫ B.d (n - 1 - 1) (n - 1) := by
    simpa only [K, B, localizedComplex, a, u₀, v, v₀,
      Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_map_f,
      Functor.map_comp, Functor.map_add] using congrArg T.map
        (mappingCone.d_snd_v α (n - 1 - 1) (n - 1) (by omega))
  have hld : l ≫ K.d (n - 1) n = a.f n ≫ r.f n -
      A.d n (n + 1) ≫ l₁ := by
    simpa only [l, l₁, K, A, localizedComplex, a, r,
      Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_map_f,
      Functor.map_comp, Functor.map_sub] using congrArg T.map
        (mappingCone.inl_v_d α n (n - 1) (n + 1) (by omega) (by omega))
  have hjiso (i : ℤ) (hi : i ≠ n - 1) : IsIso (j.f i) :=
    (T.mapIso (termIso α β hβ i hi)).isIso_hom
  have lift (z : LinearMap.ker (K.d (n - 1) (n - 1 + 1)).hom) :
      ∃ (p : P.localizedModule S) (t : K.X (n - 1 - 1)),
        b p - (z : K.X (n - 1)) = K.d (n - 1 - 1) (n - 1) t := by
    obtain ⟨p, hp⟩ := (ModuleCat.epi_iff_surjective _).mp hgen (cycleClass K (n - 1) z)
    have hp' : cycleClass K (n - 1) ⟨b p, congr($(hb) p)⟩ =
        cycleClass K (n - 1) z := by
      rw [cycleClass_liftCycles K (n - 1) b hb]
      exact hp
    obtain ⟨t, ht⟩ := (cycleClass_eq_iff K (n - 1) _ z).mp hp'
    exact ⟨p, t, ht.symm⟩
  have hepig : Epi (homologyMap g n) := by
    haveI : Epi (homologyMap (j ≫ g) n) := hjg.symm ▸ hepi
    rw [homologyMap_comp] at this
    exact epi_of_epi (homologyMap j n) (homologyMap g n)
  have hmonog : Mono (homologyMap g n) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    suffices hz : ∀ x : G.homology n, homologyMap g n x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (hz (x - y) (by simp [hxy]))
    intro x hx
    obtain ⟨z, rfl⟩ := cycleClass_surjective G n x
    let e : A.X n ≅ G.X n := T.mapIso (termIso α β hβ n (by omega))
    let q : A.X n := e.inv (z : G.X n)
    have hq : j.f n q = z := congr($(e.inv_hom_id) (z : G.X n))
    have hdq : A.d n (n + 1) q = 0 := by
      haveI := hjiso (n + 1) (by omega)
      apply (ModuleCat.mono_iff_injective (j.f (n + 1))).mp inferInstance
      have h := congr($(j.comm n (n + 1)) q)
      change G.d n (n + 1) (j.f n q) = j.f (n + 1) (A.d n (n + 1) q) at h
      rw [hq, show G.d n (n + 1) z = 0 from z.property] at h
      simpa only [map_zero] using h.symm
    have haq : a.f n q = g.f n z := by
      have h := congr($(congrArg (fun (f : A ⟶ B) => f.f n) hjg) q)
      simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply, hq] using h.symm
    obtain ⟨m, hm⟩ := (cycleClass_eq_zero_iff B n _).mp
      ((cycleClass_naturality g n z).symm.trans hx)
    let c : K.X (n - 1) := l q - r.f (n - 1) m
    have hdc : K.d (n - 1) n c = 0 := by
      have h := congr($(hld) q)
      have hr := congr($(r.comm (n - 1) n) m)
      change K.d (n - 1) n (l q) = r.f n (a.f n q) - l₁ (A.d n (n + 1) q) at h
      change K.d (n - 1) n (r.f (n - 1) m) = r.f n (B.d (n - 1) n m) at hr
      dsimp [c]
      rw [map_sub, h, hdq, map_zero, sub_zero, hr, hm, haq, sub_self]
    obtain ⟨p, t, ht⟩ := lift ⟨c, by change K.d (n - 1) (n - 1 + 1) c = 0; rw [show n - 1 + 1 = n by omega]; exact hdc⟩
    have hu : u (b p) - q = -A.d (n - 1) n (u₀ t) := by
      have h := congrArg u ht
      have h1 := congr($(hlu) q)
      have h2 := congr($(hru) m)
      have h3 := congr($(hdu) t)
      change u (b p - c) = u (K.d (n - 1 - 1) (n - 1) t) at h
      change u (l q) = q at h1
      change u (r.f (n - 1) m) = 0 at h2
      change u (K.d (n - 1 - 1) (n - 1) t) = -A.d (n - 1) n (u₀ t) at h3
      simpa only [c, map_sub, h1, h2, sub_zero] using h.trans h3
    have hq' : q = u (b p) + A.d (n - 1) n (u₀ t) := by
      calc
        q = u (b p) - (u (b p) - q) := by abel
        _ = u (b p) + A.d (n - 1) n (u₀ t) := by rw [hu]; abel
    apply (cycleClass_eq_zero_iff G n z).mpr
    refine ⟨j.f (n - 1) (u₀ t) - s p, ?_⟩
    have h1 := congr($(j.comm (n - 1) n) (u₀ t))
    have h2 := hs_apply p
    change G.d (n - 1) n (j.f (n - 1) (u₀ t)) = j.f n (A.d (n - 1) n (u₀ t)) at h1
    rw [map_sub, h1, h2, sub_neg_eq_add, ← map_add, add_comm, ← hq', hq]
  haveI := hepig
  haveI := hmonog
  refine ⟨(quasiIsoAt_iff_isIso_homologyMap g n).mpr (isIso_of_mono_of_epi _), ?_⟩
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro y
  obtain ⟨z, rfl⟩ := cycleClass_surjective B (n - 1) y
  let z₀ : B.X (n - 1) := z
  have hdz : K.d (n - 1) n (r.f (n - 1) z₀) = 0 := by
    have h := congr($(r.comm (n - 1) n) z₀)
    change K.d (n - 1) n (r.f (n - 1) z₀) = r.f n (B.d (n - 1) n z₀) at h
    have hz : B.d (n - 1) (n - 1 + 1) z₀ = 0 := z.property
    rw [show n - 1 + 1 = n by omega] at hz
    rw [hz, map_zero] at h
    exact h
  obtain ⟨p, t, ht⟩ := lift ⟨r.f (n - 1) z₀, by change K.d (n - 1) (n - 1 + 1) _ = 0; rw [show n - 1 + 1 = n by omega]; exact hdz⟩
  have hu : u (b p) = -A.d (n - 1) n (u₀ t) := by
    have h := congrArg u ht
    have h1 := congr($(hru) z₀)
    have h2 := congr($(hdu) t)
    change u (b p - r.f (n - 1) z₀) = u (K.d (n - 1 - 1) (n - 1) t) at h
    change u (r.f (n - 1) z₀) = 0 at h1
    change u (K.d (n - 1 - 1) (n - 1) t) = -A.d (n - 1) n (u₀ t) at h2
    simpa only [map_sub, h1, sub_zero] using h.trans h2
  have hv : v (b p) - z₀ = a.f (n - 1) (u₀ t) +
      B.d (n - 1 - 1) (n - 1) (v₀ t) := by
    have h := congrArg v ht
    have h1 := congr($(hrv) z₀)
    have h2 := congr($(hdv) t)
    change v (b p - r.f (n - 1) z₀) = v (K.d (n - 1 - 1) (n - 1) t) at h
    change v (r.f (n - 1) z₀) = z₀ at h1
    change v (K.d (n - 1 - 1) (n - 1) t) = a.f (n - 1) (u₀ t) +
      B.d (n - 1 - 1) (n - 1) (v₀ t) at h2
    simpa only [map_sub, h1] using h.trans h2
  let w : G.X (n - 1) := s p - j.f (n - 1) (u₀ t)
  have hdw : G.d (n - 1) n w = 0 := by
    have h1 := hs_apply p
    have h2 := congr($(j.comm (n - 1) n) (u₀ t))
    change G.d (n - 1) n (j.f (n - 1) (u₀ t)) = j.f n (A.d (n - 1) n (u₀ t)) at h2
    dsimp only [w]
    rw [map_sub, h1, h2, hu, map_neg, neg_neg, sub_self]
  refine ⟨cycleClass G (n - 1) ⟨w, by change G.d (n - 1) (n - 1 + 1) w = 0; rw [show n - 1 + 1 = n by omega]; exact hdw⟩, ?_⟩
  change homologyMap g (n - 1) _ = _
  rw [cycleClass_naturality]
  apply (cycleClass_eq_iff B (n - 1) _ z).mpr
  refine ⟨v₀ t, ?_⟩
  have h1 := congr($(hsg) p)
  have h2 := congr($(congrArg (fun (f : A ⟶ B) => f.f (n - 1)) hjg) (u₀ t))
  change g.f (n - 1) (s p) = v (b p) at h1
  change g.f (n - 1) (j.f (n - 1) (u₀ t)) = a.f (n - 1) (u₀ t) at h2
  change B.d (n - 1 - 1) (n - 1) (v₀ t) = g.f (n - 1) w - z₀
  dsimp only [w]
  rw [map_sub, h1, h2]
  calc
    B.d (n - 1 - 1) (n - 1) (v₀ t) =
        (v (b p) - z₀) - a.f (n - 1) (u₀ t) := by rw [hv]; abel
    _ = _ := by abel

/-- One step improves the local comparison bound from `n` to `n - 1`, including
both boundary degrees, while retaining every higher isomorphism. -/
theorem localized_comparison_improves {F M : CochainComplex (ModuleCat R) ℤ}
    (α : F ⟶ M) {n : ℤ} {P : ModuleCat R}
    (β : P ⟶ (mappingCone α).X (n - 1))
    (hβ : β ≫ (mappingCone α).d (n - 1) n = 0) (S : Submonoid R)
    (hiso : ∀ i : ℤ, n < i → QuasiIsoAt
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map α) i)
    (hepi : Epi (homologyMap
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map α) n))
    (hgen : Epi (localizedHomologyMap S (mappingCone α) (n - 1) β
      (by rw [show n - 1 + 1 = n by omega]; exact hβ))) :
    (∀ i : ℤ, n ≤ i → QuasiIsoAt
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (comparison α β hβ)) i) ∧
    Epi (homologyMap (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (comparison α β hβ)) (n - 1)) := by
  obtain ⟨hcut, hprev⟩ := localized_boundary_comparison α β hβ S hepi hgen
  refine ⟨fun i hi => ?_, hprev⟩
  by_cases h : i = n
  · subst i
    exact hcut
  · letI := hiso i (by omega)
    exact quasiIsoAt_map_comparison α β hβ (ModuleCat.localizedModuleFunctor S) i (by omega)

/-- Finiteness of the required actual localized cone homology, derived from the local
pseudo-coherence of M and the comparison bound. -/
theorem localizedCone_homology_finite {F M : CochainComplex (ModuleCat R) ℤ}
    (α : F ⟶ M) (b n : ℤ) [F.IsStrictlyLE b] (hF : F.IsTermwiseFiniteFree)
    (S : Submonoid R)
    (hM : CategoryTheory.CochainComplex.IsPseudoCoherent (localizedComplex S M))
    (hiso : ∀ j : ℤ, n < j → QuasiIsoAt
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map α) j)
    (hepi : Epi (homologyMap
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map α) n)) :
    Module.Finite (Localization S) ((localizedComplex S (mappingCone α)).homology (n - 1)) := by
  let T := ModuleCat.localizedModuleFunctor S
  let α' := (T.mapHomologicalComplex (ComplexShape.up ℤ)).map α
  haveI : (localizedComplex S F).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact T.map_isZero (F.isZero_of_isStrictlyLE b i hi)
  have hF' : (localizedComplex S F).IsTermwiseFiniteFree := by
    letI := hF
    refine ⟨fun i => ?_⟩
    letI := ModuleCat.localizedModule_isLocalizedModule (F.X i) S
    exact ⟨Module.Free.of_basis ((Module.Free.chooseBasis R (F.X i)).ofIsLocalizedModule
      (Localization S) S ((F.X i).localizedModuleMkLinearMap S)),
      Module.Finite.of_isLocalizedModule S ((F.X i).localizedModuleMkLinearMap S)⟩
  have hC := CategoryTheory.CochainComplex.IsPseudoCoherent.mappingCone_of_boundedAbove_finiteFree
    α' b hF' hM
  let e := mappingCone.mapHomologicalComplexIso α T
  have hK : CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex S (mappingCone α)) := by
    obtain ⟨E, hb, hfree, q, hq⟩ := hC
    letI := hq
    exact ⟨E, hb, hfree, q ≫ DerivedCategory.Q.map e.inv, inferInstance⟩
  apply CategoryTheory.CochainComplex.IsPseudoCoherent.topHomology_finite hK (n - 1)
  intro j hj
  exact (CategoryTheory.CochainComplex.mappingCone_isZero_homology α' n hiso hepi j
    (by omega)).of_iso ((homologyFunctor _ _ j).mapIso e)

theorem closed_predecessor_iff (K : CochainComplex (ModuleCat R) ℤ) (n : ℤ)
    {P : ModuleCat R} (β : P ⟶ K.X (n - 1)) :
    β ≫ K.d (n - 1) (n - 1 + 1) = 0 ↔ β ≫ K.d (n - 1) n = 0 :=
  (congrArg (fun j : ℤ => β ≫ K.d (n - 1) j = 0)
    (show n - 1 + 1 = n by omega)).to_iff

/-- On a finite family of principal opens, the local pseudo-coherent comparisons supply
an actual common finite-free closed lift into the global mapping cone.  Its localized
homology morphisms are canonical and epimorphic on every member of the family. -/
theorem exists_finiteFree_localizedCone_lift {F M : CochainComplex (ModuleCat R) ℤ}
    (α : F ⟶ M) (b n : ℤ) [F.IsStrictlyLE b] (hF : F.IsTermwiseFiniteFree)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M))
    (hiso : ∀ i j, n < j → QuasiIsoAt
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α) j)
    (hepi : ∀ i, Epi (homologyMap
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α) n)) :
    ∃ (r : ℕ) (β : ModuleCat.of R (Fin r → R) ⟶ (mappingCone α).X (n - 1))
      (hβ : β ≫ (mappingCone α).d (n - 1) n = 0),
      ∀ i, Epi (localizedHomologyMap (Submonoid.powers (f i))
        (mappingCone α) (n - 1) β ((closed_predecessor_iff (mappingCone α) n β).mpr hβ)) := by
  letI (i : ι) := localizedCone_homology_finite α b n hF
    (Submonoid.powers (f i)) (hM i) (hiso i) (hepi i)
  obtain ⟨r, β, hβ, hepi⟩ := exists_finiteFree_closed_lift (mappingCone α) (n - 1)
    (fun i => Submonoid.powers (f i))
  exact ⟨r, β, (closed_predecessor_iff (mappingCone α) n β).mp hβ, hepi⟩


set_option backward.defeqAttrib.useBackward false

/-- Pseudo-coherence gives an actual high-degree vanishing bound.  Only the
bounded-above model in its definition is used, so no Noetherian hypothesis is needed. -/
theorem exists_homology_vanishing_bound (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : CategoryTheory.CochainComplex.IsPseudoCoherent K) :
    ∃ b : ℤ, ∀ j : ℤ, b < j → IsZero (K.homology j) := by
  obtain ⟨E, ⟨b, hb⟩, _, α, hα⟩ := hK
  letI := hb
  letI := hα
  refine ⟨b, fun j hj => ?_⟩
  let e : E.homology j ≅ K.homology j :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).app E).symm ≪≫
      asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map α) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).app K
  exact (E.isZero_of_isLE b j hj).of_iso e.symm

/-- A finite family of local pseudo-coherent complexes has a common vanishing cutoff.
The cutoff includes its boundary degree, as required to start with the zero map.
The construction of the bound also covers the empty family. -/
theorem exists_common_vanishing_cutoff (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M)) :
    ∃ n : ℤ, ∀ i j, n ≤ j →
      IsZero ((localizedComplex (Submonoid.powers (f i)) M).homology j) := by
  classical
  letI := Fintype.ofFinite ι
  have each (i : ι) := exists_homology_vanishing_bound _ (hM i)
  choose b hb using each
  let s : Finset ℤ := Finset.univ.image b ∪ {0}
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  refine ⟨s.max' hs + 1, fun i j hj => hb i j ?_⟩
  have hi : b i ≤ s.max' hs := Finset.le_max' s _ (by simp [s])
  omega

/-- The initial approximation is the canonical zero complex and its zero comparison.
No model or generators are selected in this data declaration. -/
def initialComparison (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (HomologicalComplex.zero : CochainComplex (ModuleCat.{u} R) ℤ) ⟶ M := 0

/-- Local vanishing makes the initial comparison an isomorphism in that degree. -/
theorem quasiIsoAt_initialComparison (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (S : Submonoid R) (j : ℤ)
    (hM : IsZero ((localizedComplex S M).homology j)) :
    QuasiIsoAt (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (initialComparison M)) j := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hzero : IsZero ((localizedComplex S (HomologicalComplex.zero : CochainComplex (ModuleCat.{u} R) ℤ)).homology j) := by
    apply (homologyFunctor (ModuleCat (Localization S)) (ComplexShape.up ℤ) j).map_isZero
    exact ((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
      (ComplexShape.up ℤ)).map_isZero HomologicalComplex.isZero_zero
  exact hzero.isIso hM _

/-- One actual attachment, with both support bounds, the local comparison bound,
and the specified inclusion retained.  The supplied finite-free lift is obtained from
the proved finite-cover denominator-clearing theorem, then the maps are exactly
`inclusion` and `comparison`. -/
theorem exists_bounded_attachment {F M : CochainComplex (ModuleCat.{u} R) ℤ}
    (α : F ⟶ M) (b n : ℤ) [F.IsStrictlyLE b] [F.IsStrictlyGE n]
    (hF : F.IsTermwiseFiniteFree) (hnb : n - 1 ≤ b)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M))
    (hiso : ∀ i j, n < j → QuasiIsoAt
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α) j)
    (hepi : ∀ i, Epi (homologyMap
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α) n)) :
    ∃ (G : CochainComplex (ModuleCat.{u} R) ℤ) (ιFG : F ⟶ G) (γ : G ⟶ M),
      ιFG ≫ γ = α ∧ G.IsStrictlyLE b ∧ G.IsStrictlyGE (n - 1) ∧
      G.IsTermwiseFiniteFree ∧
      (∀ j, j ≠ n - 1 → IsIso (ιFG.f j)) ∧
      (∀ i j, n - 1 < j → QuasiIsoAt
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map γ) j) ∧
      (∀ i, Epi (homologyMap
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map γ) (n - 1))) := by
  rcases exists_finiteFree_localizedCone_lift (R := R) (F := F) (M := M)
    α b n hF (ι := ι) f hM hiso hepi with ⟨r, β, hβ, hgen⟩
  refine ⟨complex α β hβ, inclusion α β hβ, comparison α β hβ,
    inclusion_comparison α β hβ, isStrictlyLE α β hβ b hnb,
    isStrictlyGE α β hβ, ?_, ?_, ?_, ?_⟩
  · have hzero := F.isZero_of_isStrictlyGE n (n - 1) (by omega)
    refine ⟨fun j => ?_⟩
    by_cases hj : j = n - 1
    · subst j
      let e := newTermIso α β hβ hzero
      exact ⟨Module.Free.of_equiv e.symm.toLinearEquiv,
        Module.Finite.equiv e.symm.toLinearEquiv⟩
    · let e := termIso α β hβ j hj
      letI := hF
      exact ⟨Module.Free.of_equiv e.toLinearEquiv, Module.Finite.equiv e.toLinearEquiv⟩
  · intro j hj
    exact (termIso α β hβ j hj).isIso_hom
  · intro i j hj
    exact (localized_comparison_improves α β hβ (Submonoid.powers (f i))
      (hiso i) (hepi i) (hgen i)).1 j (by omega)
  · intro i
    exact (localized_comparison_improves α β hβ (Submonoid.powers (f i))
      (hiso i) (hepi i) (hgen i)).2

/-- Every finite depth of the downward construction is realized by actual attachments,
starting with zero.  All depths retain the same upper bound `n - 1`.
This finite-depth assertion does not select an infinite tower or assert its compatibility. -/
theorem exists_finite_depth_approximation (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M))
    (n : ℤ) (hvanish : ∀ i j, n ≤ j →
      IsZero ((localizedComplex (Submonoid.powers (f i)) M).homology j)) :
    ∀ k : ℕ, ∃ (F : CochainComplex (ModuleCat.{u} R) ℤ) (α : F ⟶ M),
      F.IsStrictlyLE (n - 1) ∧ F.IsStrictlyGE (n - k) ∧ F.IsTermwiseFiniteFree ∧
      (∀ i j, n - k < j → QuasiIsoAt
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) j) ∧
      (∀ i, Epi (homologyMap
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) (n - k))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨HomologicalComplex.zero, initialComparison M, ?_, ?_, inferInstance, ?_, ?_⟩
    · rw [CochainComplex.isStrictlyLE_iff]
      intro j hj
      exact isZero_zero _
    · rw [CochainComplex.isStrictlyGE_iff]
      intro j hj
      exact isZero_zero _
    · intro i j hj
      exact quasiIsoAt_initialComparison M (Submonoid.powers (f i)) j
        (hvanish i j (by simpa using le_of_lt hj))
    · intro i
      rw [show (n - (0 : ℕ) : ℤ) = n by omega]
      haveI := quasiIsoAt_initialComparison M (Submonoid.powers (f i)) n
        (hvanish i n le_rfl)
      haveI := (quasiIsoAt_iff_isIso_homologyMap _ n).mp
        (inferInstance : QuasiIsoAt
          (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (initialComparison M)) n)
      infer_instance
  | succ k ih =>
    obtain ⟨F, α, hle, hge, hfree, hiso, hepi⟩ := ih
    letI := hle
    letI := hge
    obtain ⟨G, _, γ, _, hle', hge', hfree', _, hiso', hepi'⟩ :=
      exists_bounded_attachment α (n - 1) (n - k) hfree (by omega) f hM hiso hepi
    have hcut : n - (↑(Nat.succ k) : ℤ) = n - k - 1 := by omega
    refine ⟨G, γ, hle', ?_, hfree', ?_, ?_⟩
    · rw [hcut]
      exact hge'
    · intro i j hj
      exact hiso' i j (by omega)
    · rw [hcut]
      exact hepi'


/-- A single compatible descending diagram, built from zero by the specified cone
attachments.  The only choices in the existence proof are finite families of actual
closed global cycles supplied by the proved finite-cover lifting theorem.  Neither
successor complexes nor transition maps are chosen from stage-existence assertions.
The last clause records the exact attachment formulas at every stage. -/
theorem exists_attachment_diagram (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M))
    (n : ℤ) (hvanish : ∀ i j, n ≤ j →
      IsZero ((localizedComplex (Submonoid.powers (f i)) M).homology j)) :
    ∃ (D : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (α : ∀ k, D.obj k ⟶ M),
      D.obj 0 = HomologicalComplex.zero ∧ α 0 = 0 ∧
      (∀ k, (D.obj k).IsStrictlyLE (n - 1)) ∧
      (∀ k, (D.obj k).IsStrictlyGE (n - k)) ∧
      (∀ k, (D.obj k).IsTermwiseFiniteFree) ∧
      (∀ k l (hkl : k ≤ l), D.map (homOfLE hkl) ≫ α l = α k) ∧
      (∀ (k : ℕ) (j : ℤ), j ≠ n - k - 1 →
        IsIso ((D.map (homOfLE (Nat.le_succ k))).f j)) ∧
      (∀ (k : ℕ) i j, n - k < j → QuasiIsoAt
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (α k)) j) ∧
      (∀ (k : ℕ) i, Epi (homologyMap
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (α k)) (n - k))) ∧
      (∀ k, ∃ (r : ℕ)
          (β : ModuleCat.of R (Fin r → R) ⟶ (mappingCone (α k)).X (n - k - 1))
          (hβ : β ≫ (mappingCone (α k)).d (n - k - 1) (n - k) = 0)
          (hstage : D.obj (k + 1) = complex (α k) β hβ),
        D.map (homOfLE (Nat.le_succ k)) = inclusion (α k) β hβ ≫ eqToHom hstage.symm ∧
          α (k + 1) = eqToHom hstage ≫ comparison (α k) β hβ ∧
          ∀ i, Epi (localizedHomologyMap (Submonoid.powers (f i))
            (mappingCone (α k)) (n - k - 1) β
              ((closed_predecessor_iff (mappingCone (α k)) (n - k) β).mpr hβ))) := by
  classical
  let A (k : ℕ) :=
    {p : Σ F : CochainComplex (ModuleCat.{u} R) ℤ, F ⟶ M //
      p.1.IsStrictlyLE (n - 1) ∧ p.1.IsStrictlyGE (n - k) ∧
      p.1.IsTermwiseFiniteFree ∧
      (∀ i j, n - k < j → QuasiIsoAt
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map p.2) j) ∧
      (∀ i, Epi (homologyMap
        (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map p.2) (n - k)))}
  have lifts (k : ℕ) (a : A k) := by
    letI := a.property.1
    exact exists_finiteFree_localizedCone_lift (R := R) (F := a.val.1) (M := M)
      a.val.2 (n - 1) (n - k) a.property.2.2.1 (ι := ι) f hM a.property.2.2.2.1 a.property.2.2.2.2
  choose r β hβ hgen using lifts
  let a₀ : A 0 := by
    refine ⟨⟨HomologicalComplex.zero, initialComparison M⟩, ?_, ?_, inferInstance, ?_, ?_⟩
    · rw [CochainComplex.isStrictlyLE_iff]
      intro j hj
      exact isZero_zero _
    · rw [CochainComplex.isStrictlyGE_iff]
      intro j hj
      exact isZero_zero _
    · intro i j hj
      exact quasiIsoAt_initialComparison M (Submonoid.powers (f i)) j
        (hvanish i j (by omega))
    · intro i
      rw [show (n - (0 : ℕ) : ℤ) = n by omega]
      letI := quasiIsoAt_initialComparison M (Submonoid.powers (f i)) n (hvanish i n le_rfl)
      infer_instance
  let next (k : ℕ) (a : A k) : A (k + 1) := by
    letI := a.property.1
    letI := a.property.2.1
    let γ := a.val.2
    let b := β k a
    let hb := hβ k a
    have hcut : n - (↑(k + 1) : ℤ) = n - k - 1 := by omega
    refine ⟨⟨complex γ b hb, comparison γ b hb⟩,
      isStrictlyLE γ b hb (n - 1) (by omega), ?_, ?_, ?_, ?_⟩
    · rw [hcut]
      exact isStrictlyGE γ b hb
    · have hzero := a.val.1.isZero_of_isStrictlyGE (n - k) (n - k - 1) (by omega)
      refine ⟨fun j => ?_⟩
      by_cases hj : j = n - k - 1
      · subst j
        let e := newTermIso γ b hb hzero
        exact ⟨Module.Free.of_equiv e.symm.toLinearEquiv,
          Module.Finite.equiv e.symm.toLinearEquiv⟩
      · letI := a.property.2.2.1
        let e := termIso γ b hb j hj
        exact ⟨Module.Free.of_equiv e.toLinearEquiv,
          Module.Finite.equiv e.toLinearEquiv⟩
    · intro i j hj
      exact (localized_comparison_improves γ b hb (Submonoid.powers (f i))
        (a.property.2.2.2.1 i) (a.property.2.2.2.2 i) (hgen k a i)).1 j (by omega)
    · rw [hcut]
      intro i
      exact (localized_comparison_improves γ b hb (Submonoid.powers (f i))
        (a.property.2.2.2.1 i) (a.property.2.2.2.2 i) (hgen k a i)).2
  let a : (k : ℕ) → A k := fun k => Nat.rec a₀ (fun k a => next k a) k
  let μ (k : ℕ) : (a k).val.1 ⟶ (a (k + 1)).val.1 :=
    inclusion (a k).val.2 (β k (a k)) (hβ k (a k))
  let D := Functor.ofSequence μ
  let α (k : ℕ) : D.obj k ⟶ M := (a k).val.2
  have hμ (k : ℕ) : μ k ≫ α (k + 1) = α k :=
    inclusion_comparison (a k).val.2 (β k (a k)) (hβ k (a k))
  let τ : D ⟶ (Functor.const ℕ).obj M := NatTrans.ofSequence α (by
    intro k
    change D.map (homOfLE (Nat.le_succ k)) ≫ α (k + 1) = α k ≫ 𝟙 M
    have hmap : D.map (homOfLE (Nat.le_succ k)) = μ k :=
      Functor.ofSequence_map_homOfLE_succ μ k
    rw [hmap]
    exact (hμ k).trans (Category.comp_id (α k)).symm)
  refine ⟨D, α, rfl, rfl, (fun k => (a k).property.1),
    (fun k => (a k).property.2.1), (fun k => (a k).property.2.2.1), ?_, ?_,
    (fun k => (a k).property.2.2.2.1), (fun k => (a k).property.2.2.2.2), ?_⟩
  · intro k l hkl
    have ht := τ.naturality (homOfLE hkl)
    change D.map (homOfLE hkl) ≫ α l = α k ≫ 𝟙 M at ht
    exact ht.trans (Category.comp_id (α k))
  · intro k j hj
    change IsIso (((Functor.ofSequence μ).map (homOfLE (Nat.le_succ k))).f j)
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (termIso (a k).val.2 (β k (a k)) (hβ k (a k)) j hj).isIso_hom
  · intro k
    refine ⟨r k (a k), β k (a k), hβ k (a k), rfl, ?_, ?_, hgen k (a k)⟩
    · simpa only [eqToHom_refl, Category.comp_id] using
        (Functor.ofSequence_map_homOfLE_succ μ k)
    · simp only [eqToHom_refl, Category.id_comp]
      rfl

/-! Degreewise stabilization of an explicitly supplied diagram of approximations.
The diagram is data, rather than a field asserting that later stages exist.  All
identifications below invert its specified transition maps, after proving that
these maps are isomorphisms.  No stage or isomorphism is selected. -/

namespace Stabilization

variable {C : Type w} [Category.{v} C] [HasZeroMorphisms C]
  (D : ℕ ⥤ CochainComplex C ℤ) (s : ℤ → ℕ)

/-- From stage `s i` onward, the specified transition maps in degree `i` are invertible. -/
def IsStable : Prop :=
  ∀ (i : ℤ) (a b : ℕ) (hab : a ≤ b), s i ≤ a →
    IsIso ((D.map (homOfLE hab)).f i)

variable (hstable : IsStable D s)

/-- Identify a stable term with any later stage by the diagram's own transition map. -/
def termIso (i : ℤ) (k : ℕ) (hk : s i ≤ k) :
    (D.obj (s i)).X i ≅ (D.obj k).X i :=
  letI := hstable i (s i) k hk le_rfl
  asIso ((D.map (homOfLE hk)).f i)

@[reassoc]
theorem termIso_hom_comp (i : ℤ) (k l : ℕ) (hk : s i ≤ k) (hkl : k ≤ l) :
    (termIso D s hstable i k hk).hom ≫ (D.map (homOfLE hkl)).f i =
      (termIso D s hstable i l (hk.trans hkl)).hom := by
  change (D.map (homOfLE hk)).f i ≫ (D.map (homOfLE hkl)).f i = _
  rw [← HomologicalComplex.comp_f, ← D.map_comp]
  rfl

@[reassoc]
theorem termIso_inv_comp_hom (i : ℤ) (k l : ℕ) (hk : s i ≤ k) (hkl : k ≤ l) :
    (termIso D s hstable i k hk).inv ≫
      (termIso D s hstable i l (hk.trans hkl)).hom =
        (D.map (homOfLE hkl)).f i := by
  rw [← termIso_hom_comp D s hstable i k l hk hkl]
  simp

/-- The differential is transported through the first stage containing both stable terms. -/
def differential (i j : ℤ) : (D.obj (s i)).X i ⟶ (D.obj (s j)).X j :=
  (termIso D s hstable i (max (s i) (s j)) (le_max_left _ _)).hom ≫
    (D.obj (max (s i) (s j))).d i j ≫
    (termIso D s hstable j (max (s i) (s j)) (le_max_right _ _)).inv

/-- The transported differential agrees with the differential at every common later stage.
This is the independence of the stage used to compare the two stable terms. -/
@[reassoc]
theorem differential_comp_termIso (i j : ℤ) (k : ℕ) (hi : s i ≤ k) (hj : s j ≤ k) :
    differential D s hstable i j ≫ (termIso D s hstable j k hj).hom =
      (termIso D s hstable i k hi).hom ≫ (D.obj k).d i j := by
  let p := max (s i) (s j)
  have hp : p ≤ k := max_le hi hj
  change ((termIso D s hstable i p (le_max_left _ _)).hom ≫
    (D.obj p).d i j ≫ (termIso D s hstable j p (le_max_right _ _)).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc,
    termIso_inv_comp_hom D s hstable j p k (le_max_right _ _) hp,
    ← (D.map (homOfLE hp)).comm i j, ← Category.assoc,
    termIso_hom_comp D s hstable i p k (le_max_left _ _) hp]

/-- The same differential computed at an arbitrary common late stage. -/
theorem differential_eq_at_stage (i j : ℤ) (k : ℕ) (hi : s i ≤ k) (hj : s j ≤ k) :
    differential D s hstable i j = (termIso D s hstable i k hi).hom ≫
      (D.obj k).d i j ≫ (termIso D s hstable j k hj).inv := by
  apply (cancel_mono (termIso D s hstable j k hj).hom).mp
  rw [differential_comp_termIso D s hstable i j k hi hj]
  simp

theorem differential_shape (i j : ℤ) (hij : ¬(ComplexShape.up ℤ).Rel i j) :
    differential D s hstable i j = 0 := by
  simp [differential, HomologicalComplex.shape _ i j hij]

theorem differential_comp_differential (i j k : ℤ) :
    differential D s hstable i j ≫ differential D s hstable j k = 0 := by
  let l := max (s i) (max (s j) (s k))
  have hi : s i ≤ l := le_max_left _ _
  have hj : s j ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have hk : s k ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  apply (cancel_mono (termIso D s hstable k l hk).hom).mp
  rw [Category.assoc, differential_comp_termIso D s hstable j k l hj hk,
    ← Category.assoc, differential_comp_termIso D s hstable i j l hi hj]
  simp

/-- The actual stabilized complex.  Its degree `i` term is exactly the term at stage `s i`. -/
def complex : CochainComplex C ℤ where
  X i := (D.obj (s i)).X i
  d := differential D s hstable
  shape := differential_shape D s hstable
  d_comp_d' i j k _ _ := differential_comp_differential D s hstable i j k

@[simp]
theorem complex_X (i : ℤ) : (complex D s hstable).X i = (D.obj (s i)).X i := rfl

@[simp]
theorem complex_d (i j : ℤ) :
    (complex D s hstable).d i j = differential D s hstable i j := rfl

/-- The component of the canonical map from a stage to the stabilized complex. -/
def stageComponent (k : ℕ) (i : ℤ) : (D.obj k).X i ⟶ (D.obj (s i)).X i :=
  (D.map (homOfLE (le_max_left k (s i)))).f i ≫
    (termIso D s hstable i (max k (s i)) (le_max_right _ _)).inv

/-- Computing a stage component in any sufficiently late stage gives its transition map. -/
@[reassoc]
theorem stageComponent_comp_termIso (k l : ℕ) (i : ℤ) (hkl : k ≤ l) (hi : s i ≤ l) :
    stageComponent D s hstable k i ≫ (termIso D s hstable i l hi).hom =
      (D.map (homOfLE hkl)).f i := by
  let p := max k (s i)
  have hp : p ≤ l := max_le hkl hi
  change ((D.map (homOfLE (le_max_left k (s i)))).f i ≫
    (termIso D s hstable i p (le_max_right _ _)).inv) ≫ _ = _
  rw [Category.assoc, termIso_inv_comp_hom D s hstable i p l (le_max_right _ _) hp,
    ← HomologicalComplex.comp_f, ← D.map_comp]
  rfl

/-- Once degree `i` is stable, the canonical map from stage `k` is the specified inverse. -/
theorem stageComponent_eq_inv (k : ℕ) (i : ℤ) (hi : s i ≤ k) :
    stageComponent D s hstable k i = (termIso D s hstable i k hi).inv := by
  apply (cancel_mono (termIso D s hstable i k hi).hom).mp
  rw [stageComponent_comp_termIso D s hstable k k i le_rfl hi]
  simp

/-- Canonical chain map from each stage to the stabilized complex. -/
def fromStage (k : ℕ) : D.obj k ⟶ complex D s hstable where
  f i := stageComponent D s hstable k i
  comm' i j _ := by
    let l := max k (max (s i) (s j))
    have hkl : k ≤ l := le_max_left _ _
    have hi : s i ≤ l := (le_max_left _ _).trans (le_max_right _ _)
    have hj : s j ≤ l := (le_max_right _ _).trans (le_max_right _ _)
    apply (cancel_mono (termIso D s hstable j l hj).hom).mp
    change (stageComponent D s hstable k i ≫ differential D s hstable i j) ≫ _ = _
    rw [Category.assoc, differential_comp_termIso D s hstable i j l hi hj,
      ← Category.assoc, stageComponent_comp_termIso D s hstable k l i hkl hi,
      Category.assoc, stageComponent_comp_termIso D s hstable k l j hkl hj]
    exact (D.map (homOfLE hkl)).comm i j

@[simp]
theorem fromStage_f (k : ℕ) (i : ℤ) :
    (fromStage D s hstable k).f i = stageComponent D s hstable k i := rfl

/-- All stage maps commute with the original transitions, including composites. -/
@[reassoc (attr := simp)]
theorem transition_fromStage (k l : ℕ) (hkl : k ≤ l) :
    D.map (homOfLE hkl) ≫ fromStage D s hstable l = fromStage D s hstable k := by
  ext i
  let p := max l (s i)
  have hlp : l ≤ p := le_max_left _ _
  have hi : s i ≤ p := le_max_right _ _
  apply (cancel_mono (termIso D s hstable i p hi).hom).mp
  change ((D.map (homOfLE hkl)).f i ≫ stageComponent D s hstable l i) ≫ _ =
    stageComponent D s hstable k i ≫ _
  rw [Category.assoc, stageComponent_comp_termIso D s hstable l p i hlp hi,
    stageComponent_comp_termIso D s hstable k p i (hkl.trans hlp) hi,
    ← HomologicalComplex.comp_f, ← D.map_comp]
  rfl

theorem isIso_fromStage_f (k : ℕ) (i : ℤ) (hi : s i ≤ k) :
    IsIso ((fromStage D s hstable k).f i) := by
  change IsIso (stageComponent D s hstable k i)
  rw [stageComponent_eq_inv D s hstable k i hi]
  infer_instance

/-- A homology degree is stable once its incoming, middle and outgoing terms are stable. -/
theorem quasiIsoAt_fromStage [CategoryWithHomology C] (k : ℕ) (i : ℤ)
    (hprev : s (i - 1) ≤ k) (hi : s i ≤ k) (hnext : s (i + 1) ≤ k) :
    QuasiIsoAt (fromStage D s hstable k) i := by
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  let τ := (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ)
    (i - 1) i (i + 1)).map (fromStage D s hstable k)
  haveI : IsIso τ.τ₁ := isIso_fromStage_f D s hstable k (i - 1) hprev
  haveI : IsIso τ.τ₂ := isIso_fromStage_f D s hstable k i hi
  haveI : IsIso τ.τ₃ := isIso_fromStage_f D s hstable k (i + 1) hnext
  change ShortComplex.QuasiIso τ
  haveI := ShortComplex.isIso_of_isIso τ
  infer_instance

/-- Stabilization preserves a single upper support bound shared by all stages. -/
theorem isStrictlyLE (b : ℤ) (hb : ∀ k, (D.obj k).IsStrictlyLE b) :
    (complex D s hstable).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  letI := hb (s i)
  exact (D.obj (s i)).isZero_of_isStrictlyLE b i hi

variable {M : CochainComplex C ℤ} (α : ∀ k, D.obj k ⟶ M)
  (hα : ∀ k l (hkl : k ≤ l), D.map (homOfLE hkl) ≫ α l = α k)

include hα in
@[reassoc]
theorem termIso_hom_comparison (i : ℤ) (k : ℕ) (hi : s i ≤ k) :
    (termIso D s hstable i k hi).hom ≫ (α k).f i = (α (s i)).f i :=
  congrArg (fun f => f.f i) (hα (s i) k hi)

include hα in
@[reassoc]
theorem termIso_inv_comparison (i : ℤ) (k : ℕ) (hi : s i ≤ k) :
    (termIso D s hstable i k hi).inv ≫ (α (s i)).f i = (α k).f i := by
  rw [← termIso_hom_comparison D s hstable α hα i k hi]
  simp

/-- The final comparison uses the already specified comparison at each stable term. -/
def comparison
    (hα : ∀ k l (hkl : k ≤ l), D.map (homOfLE hkl) ≫ α l = α k) :
    complex D s hstable ⟶ M where
  f i := (α (s i)).f i
  comm' i j _ := by
    let k := max (s i) (s j)
    have hi : s i ≤ k := le_max_left _ _
    have hj : s j ≤ k := le_max_right _ _
    symm
    change differential D s hstable i j ≫ (α (s j)).f j = _
    rw [← termIso_hom_comparison D s hstable α hα j k hj,
      ← Category.assoc, differential_comp_termIso D s hstable i j k hi hj,
      Category.assoc, ← (α k).comm i j, ← Category.assoc,
      termIso_hom_comparison D s hstable α hα i k hi]

@[simp]
theorem comparison_f (i : ℤ) :
    (comparison D s hstable α hα).f i = (α (s i)).f i := rfl

@[reassoc (attr := simp)]
theorem fromStage_comparison (k : ℕ) :
    fromStage D s hstable k ≫ comparison D s hstable α hα = α k := by
  ext i
  let l := max k (s i)
  have hkl : k ≤ l := le_max_left _ _
  have hi : s i ≤ l := le_max_right _ _
  change stageComponent D s hstable k i ≫ (α (s i)).f i = _
  rw [← termIso_hom_comparison D s hstable α hα i l hi, ← Category.assoc,
    stageComponent_comp_termIso D s hstable k l i hkl hi]
  exact congrArg (fun f => f.f i) (hα k l hkl)

/-- The final comparison is uniquely determined by its composites with the stage maps. -/
theorem comparison_unique (β : complex D s hstable ⟶ M)
    (hβ : ∀ k, fromStage D s hstable k ≫ β = α k) :
    β = comparison D s hstable α hα := by
  ext i
  haveI := isIso_fromStage_f D s hstable (s i) i le_rfl
  apply (cancel_epi ((fromStage D s hstable (s i)).f i)).mp
  exact (congrArg (fun f => f.f i) (hβ (s i))).trans
    (congrArg (fun f => f.f i) (fromStage_comparison D s hstable α hα (s i))).symm

/-- A local comparison at a stage beyond the three relevant stabilization indices
passes to the final comparison. -/
theorem quasiIsoAt_map_comparison
    {B : Type*} [Category B] [HasZeroMorphisms B] [CategoryWithHomology B]
    (T : C ⥤ B) [T.PreservesZeroMorphisms] (k : ℕ) (i : ℤ)
    (hprev : s (i - 1) ≤ k) (hi : s i ≤ k) (hnext : s (i + 1) ≤ k)
    [QuasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (α k)) i] :
    QuasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (comparison D s hstable α hα)) i := by
  let U := T.mapHomologicalComplex (ComplexShape.up ℤ)
  have h (j : ℤ) (hj : s j ≤ k) : IsIso ((U.map (fromStage D s hstable k)).f j) := by
    change IsIso (T.map ((fromStage D s hstable k).f j))
    letI := isIso_fromStage_f D s hstable k j hj
    infer_instance
  haveI : QuasiIsoAt (U.map (fromStage D s hstable k)) i := by
    rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
    let τ := (HomologicalComplex.shortComplexFunctor' B (ComplexShape.up ℤ)
      (i - 1) i (i + 1)).map (U.map (fromStage D s hstable k))
    haveI : IsIso τ.τ₁ := h (i - 1) hprev
    haveI : IsIso τ.τ₂ := h i hi
    haveI : IsIso τ.τ₃ := h (i + 1) hnext
    change ShortComplex.QuasiIso τ
    haveI := ShortComplex.isIso_of_isIso τ
    infer_instance
  haveI : QuasiIsoAt (U.map (fromStage D s hstable k) ≫
      U.map (comparison D s hstable α hα)) i := by
    rw [← U.map_comp, fromStage_comparison]
    infer_instance
  exact quasiIsoAt_of_comp_left (U.map (fromStage D s hstable k))
    (U.map (comparison D s hstable α hα)) i

/-- A descending stage with bottom degree `n - k` has stabilized in degree `i`
once `k ≥ (n - i).toNat`. -/
def descentIndex (n i : ℤ) : ℕ := (n - i).toNat

theorem descentIndex_bound (n i : ℤ) : n - (descentIndex n i : ℤ) ≤ i := by
  dsimp [descentIndex]
  omega

/-- Single-step attachment isomorphisms give stability of every composite transition. -/
theorem isStable_of_attachmentSteps (D : ℕ ⥤ CochainComplex C ℤ) (n : ℤ)
    (hstep : ∀ (k : ℕ) (i : ℤ), i ≠ n - k - 1 →
      IsIso ((D.map (homOfLE (Nat.le_succ k))).f i)) :
    IsStable D (descentIndex n) := by
  intro i a b hab hia
  induction b, hab using Nat.le_induction with
  | base =>
    have h : (homOfLE (le_refl a) : a ⟶ a) = 𝟙 a := Subsingleton.elim _ _
    rw [h, D.map_id, HomologicalComplex.id_f]
    infer_instance
  | succ b hab ih =>
    have hb : i ≠ n - b - 1 := by
      have := descentIndex_bound n i
      omega
    letI := ih
    letI := hstep b i hb
    have hcomp : D.map (homOfLE (hab.trans (Nat.le_succ b))) =
        D.map (homOfLE hab) ≫ D.map (homOfLE (Nat.le_succ b)) := by
      rw [← D.map_comp]
      rfl
    rw [hcomp, HomologicalComplex.comp_f]
    infer_instance

/-- Finite freeness is inherited from the actual stable terms, without selecting bases. -/
theorem isTermwiseFiniteFree {R : Type u} [Ring R]
    (D : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (s : ℤ → ℕ)
    (hstable : IsStable D s) (hfree : ∀ k, (D.obj k).IsTermwiseFiniteFree) :
    (complex D s hstable).IsTermwiseFiniteFree := by
  refine ⟨fun i => ?_⟩
  letI := hfree (s i)
  exact HomologicalComplex.IsTermwiseFiniteFree.out (K := D.obj (s i)) i

/-- In a descending approximation diagram the explicit stabilized comparison is
a quasi-isomorphism after every localization.  Finiteness of the principal-open
family is used to construct the stages, not in this stabilization argument. -/
theorem localized_quasiIso_comparison {R : Type u} [CommRing R]
    (D : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (hstep : ∀ (k : ℕ) (i : ℤ), i ≠ n - k - 1 →
      IsIso ((D.map (homOfLE (Nat.le_succ k))).f i))
    {M : CochainComplex (ModuleCat.{u} R) ℤ} (α : ∀ k, D.obj k ⟶ M)
    (hα : ∀ k l (hkl : k ≤ l), D.map (homOfLE hkl) ≫ α l = α k)
    (S : Submonoid R)
    (hlocal : ∀ (k : ℕ) (i : ℤ), n - k < i → QuasiIsoAt
      (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (α k)) i) :
    QuasiIso (((ModuleCat.localizedModuleFunctor S).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (comparison D (descentIndex n) (isStable_of_attachmentSteps D n hstep) α hα)) := by
  rw [quasiIso_iff]
  intro i
  let k := max (descentIndex n (i - 1))
    (max (descentIndex n i) (descentIndex n (i + 1))) + 1
  have hprev : descentIndex n (i - 1) ≤ k := by
    exact (le_max_left _ _).trans (Nat.le_succ _)
  have hi : descentIndex n i ≤ k := by
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hnext : descentIndex n (i + 1) ≤ k := by
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hki : n - (k : ℤ) < i := by
    have := descentIndex_bound n (i - 1)
    omega
  letI := hlocal k i hki
  exact quasiIsoAt_map_comparison D (descentIndex n)
    (isStable_of_attachmentSteps D n hstep) α hα (ModuleCat.localizedModuleFunctor S)
    k i hprev hi hnext

end Stabilization

/-- The descending attachment diagram stabilizes to an actual finite-free complex,
with the same upper bound and a comparison which is a quasi-isomorphism on every
specified principal open.  The final complex and map are the explicit stabilization
constructors, not witnesses selected from a final-model existence assertion. -/
theorem exists_stabilized_finiteFree_comparison (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M))
    (n : ℤ) (hvanish : ∀ i j, n ≤ j →
      IsZero ((localizedComplex (Submonoid.powers (f i)) M).homology j)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (α : P ⟶ M),
      P.IsStrictlyLE (n - 1) ∧ P.IsTermwiseFiniteFree ∧
      ∀ i, QuasiIso (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α) := by
  obtain ⟨D, α, _, _, hle, _, hfree, hα, hstep, hlocal, _, _⟩ :=
    exists_attachment_diagram M f hM n hvanish
  let s := Stabilization.descentIndex n
  have hstable := Stabilization.isStable_of_attachmentSteps D n hstep
  refine ⟨Stabilization.complex D s hstable,
    Stabilization.comparison D s hstable α hα,
    Stabilization.isStrictlyLE D s hstable (n - 1) hle,
    Stabilization.isTermwiseFiniteFree D s hstable hfree, ?_⟩
  intro i
  exact Stabilization.localized_quasiIso_comparison D n hstep α hα
    (Submonoid.powers (f i)) (fun k j hj => hlocal k i j hj)

/-- The algebraic finite-principal-open form of the descending construction in 08EE.
The finite family may be empty, and no Noetherian hypothesis is required. -/
theorem exists_localized_finiteFree_comparison (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {ι : Type*} [Finite ι] (f : ι → R)
    (hM : ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (localizedComplex (Submonoid.powers (f i)) M)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (α : P ⟶ M),
      CochainComplex.minus (ModuleCat.{u} R) P ∧ P.IsTermwiseFiniteFree ∧
      ∀ i, QuasiIso (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α) := by
  obtain ⟨n, hvanish⟩ := exists_common_vanishing_cutoff M f hM
  obtain ⟨P, α, hle, hfree, hlocal⟩ := exists_stabilized_finiteFree_comparison M f hM n hvanish
  exact ⟨P, α, ⟨n - 1, hle⟩, hfree, hlocal⟩

end ExtensionStep


namespace AffineExtension

attribute [local instance] AlgebraicGeometry.tilde.tilde_preservesZeroMorphisms

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Degreewise sheafification of the actual algebraic approximation. -/
def sheafComplex (R : CommRingCat.{u}) (P : CochainComplex (ModuleCat R) ℤ) :
    CochainComplex (Spec R).toRingedSpace.Modules ℤ :=
  ((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

/-- Sheafify the supplied comparison, keeping its source `P`. -/
def sheafComparison (R : CommRingCat.{u})
    {P M : CochainComplex (ModuleCat R) ℤ} (α : P ⟶ M) :
    sheafComplex R P ⟶ sheafComplex R M :=
  ((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map α

/-- Degreewise sheafification retains the algebraic upper bound. -/
theorem boundedAbove (R : CommRingCat.{u}) (P : CochainComplex (ModuleCat R) ℤ)
    (hP : CochainComplex.minus (ModuleCat R) P) :
    CochainComplex.minus (Spec R).toRingedSpace.Modules (sheafComplex R P) := by
  obtain ⟨n, hn⟩ := hP
  letI := hn
  refine ⟨n, ?_⟩
  change CochainComplex.IsStrictlyLE
    (((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) n
  infer_instance

/-- Each sheafified term is finite free because that very algebraic term is
finite free. No property is asserted of an arbitrary ambient representative. -/
theorem finiteFree (R : CommRingCat.{u}) (P : CochainComplex (ModuleCat R) ℤ)
    [P.IsTermwiseFiniteFree] (i : ℤ) :
    SheafOfModules.IsFiniteFree ((sheafComplex R P).X i) := by
  let I := Module.Free.ChooseBasisIndex R (P.X i)
  let b := Module.Free.chooseBasis R (P.X i)
  let e := (AlgebraicGeometry.tilde.functor R).mapIso b.repr.toModuleIso ≪≫
    AlgebraicGeometry.tildeFinsupp I
  exact ⟨⟨I, inferInstance, ⟨e⟩⟩⟩

set_option maxHeartbeats 800000 in
/-- Localized quasi-isomorphisms imply a quasi-isomorphism on the open covered
by those principal opens. The cover equality is essential: the map need not be
a quasi-isomorphism on the ambient affine scheme. -/
theorem quasiIso_restriction_of_localized_cover (R : CommRingCat.{u})
    (U : (Spec R).Opens) {ι : Type*} (f : ι → R)
    (hf : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ U)
    (hcover : U = ⨆ i, PrimeSpectrum.basicOpen (f i))
    {P M : CochainComplex (ModuleCat R) ℤ} (α : P ⟶ M)
    (hα : ∀ i, QuasiIso
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map α)) :
    QuasiIso
      ((RingedSpace.moduleRestrictionComplexToOpen (Spec R).toRingedSpace U).map
        (sheafComparison R α)) := by
  let g (i : ι) := (basicOpenIsoSpecAway (f i)).inv ≫ (Spec R).homOfLE (hf i)
  have hg : ∀ x : U.toScheme, ∃ i y, g i y = x := by
    intro x
    change {x : Spec R // x ∈ U} at x
    have hx : (x : Spec R) ∈ ⨆ i, PrimeSpectrum.basicOpen (f i) := by
      rw [← hcover]
      exact x.2
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    let W : (Spec R).Opens := PrimeSpectrum.basicOpen (f i)
    let y : W.toScheme := ⟨x.1, hi⟩
    refine ⟨i, (basicOpenIsoSpecAway (f i)).hom y, ?_⟩
    change (Spec R).homOfLE (hf i)
      ((basicOpenIsoSpecAway (f i)).inv ((basicOpenIsoSpecAway (f i)).hom y)) = x
    have he : (basicOpenIsoSpecAway (f i)).inv ((basicOpenIsoSpecAway (f i)).hom y) = y := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [he]
    apply Subtype.ext
    exact (Spec R).homOfLE_apply (hf i) y
  apply AlgebraicGeometry.tilde.quasiIso_of_openImmersion_cover g hg
  intro i
  let Rf : CommRingCat.{u} := CommRingCat.of (Localization.Away (f i))
  letI := AlgebraicGeometry.tilde.tilde_preservesZeroMorphisms Rf
  let V := Scheme.Modules.ringedSpaceEquivalence (Spec Rf)
  letI : V.functor.IsEquivalence := V.isEquivalence_functor
  letI : V.functor.Additive := ⟨by intros; rfl⟩
  letI : (AlgebraicGeometry.tilde.functor Rf).Additive :=
    ⟨by intros; exact AlgebraicGeometry.tilde.map_add _ _⟩
  let S := AlgebraicGeometry.tilde.functor Rf ⋙ V.functor
  letI : S.Additive := by dsimp [S]; infer_instance
  letI : CategoryTheory.Limits.PreservesFiniteLimits (AlgebraicGeometry.tilde.functor Rf) :=
    AlgebraicGeometry.tilde.preservesFiniteLimits Rf
  letI : CategoryTheory.Limits.PreservesFiniteColimits (AlgebraicGeometry.tilde.functor Rf) :=
    AlgebraicGeometry.tilde.preservesFiniteColimits Rf
  letI : S.PreservesHomology := inferInstance
  let L := (ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let C := NatIso.mapHomologicalComplex
    (AlgebraicGeometry.tilde.localizedTildeRestrictionIso R U (f i) (hf i)) (ComplexShape.up ℤ)
  let H := V.functor.mapHomologicalComplex (ComplexShape.up ℤ)
  let B := RingedSpace.moduleRestrictionComplexToOpen (Spec R).toRingedSpace U
  let G := (RingedSpace.Hom.IsFlat.exactPullback (g i).toShHom).obj.mapHomologicalComplex
    (ComplexShape.up ℤ)
  let eP : G.obj (B.obj (sheafComplex R P)) ≅
      (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj (L.obj P) := H.mapIso (C.app P)
  let eM : G.obj (B.obj (sheafComplex R M)) ≅
      (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj (L.obj M) := H.mapIso (C.app M)
  let a := (S.mapHomologicalComplex (ComplexShape.up ℤ)).map (L.map α)
  letI := hα i
  haveI : QuasiIso a := HomologicalComplex.quasiIso_map_of_preservesHomology (L.map α) S
  have hsource : G.map (B.map (sheafComparison R α)) =
      H.map (((AlgebraicGeometry.tilde.functor R ⋙
        (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback (g i))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) := by
    ext n
    rfl
  have htarget : a = H.map
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i)) ⋙
        AlgebraicGeometry.tilde.functor Rf).mapHomologicalComplex (ComplexShape.up ℤ)).map α) := by
    ext n
    rfl
  have hnat : G.map (B.map (sheafComparison R α)) ≫ eM.hom = eP.hom ≫ a := by
    rw [hsource, htarget]
    have h := congrArg (fun z => H.map z) (C.hom.naturality α)
    simpa only [eM, eP, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp] using h
  have heq : G.map (B.map (sheafComparison R α)) = eP.hom ≫ a ≫ eM.inv := by
    calc
      _ = (G.map (B.map (sheafComparison R α)) ≫ eM.hom) ≫ eM.inv := by simp
      _ = _ := by rw [hnat, Category.assoc]
  change QuasiIso (G.map (B.map (sheafComparison R α)))
  rw [heq]
  infer_instance

/-- Stacks 08EE on an actual open of a spectrum. The algebraic comparison
is constructed on a finite principal cover and only inverted after restriction. -/
theorem exists_on_spec_open (R : CommRingCat.{u}) (U : (Spec R).Opens)
    [QuasiCompact U.ι] (E : RingedSpace.ModuleDerived U.toScheme.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    ∃ (P : CochainComplex (Spec R).toRingedSpace.Modules ℤ)
      (e : (RingedSpace.moduleRestrictionToOpenDerived (Spec R).toRingedSpace U).obj
        (DerivedCategory.Q.obj P) ≅ E),
      CochainComplex.minus (Spec R).toRingedSpace.Modules P ∧
        ∀ i, SheafOfModules.IsFiniteFree (P.X i) := by
  classical
  letI : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace U.ι
  have hU : IsCompact (U : Set (Spec R)) := by
    simpa only [Scheme.Opens.range_ι] using isCompact_range U.ι.continuous
  obtain ⟨s, hs, hcover⟩ :=
    (isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis
      (fun f : R => (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)))
      PrimeSpectrum.isTopologicalBasis_basic_opens PrimeSpectrum.isCompact_basicOpen
      (U : Set (Spec R))).mp ⟨hU, U.isOpen⟩
  letI := hs.fintype
  let f : s → R := Subtype.val
  have hc : U = ⨆ i, PrimeSpectrum.basicOpen (f i) := by
    apply TopologicalSpace.Opens.ext
    simpa only [TopologicalSpace.Opens.coe_iSup, f, Set.iUnion_subtype] using hcover
  have hf (i : s) : PrimeSpectrum.basicOpen (f i) ≤ U := by
    rw [hc]
    exact le_iSup_of_le i le_rfl
  let M := Scheme.DerivedQCoh.affineOpenModuleComplex R U E hE
  have hM := Scheme.DerivedQCoh.affineOpenModuleComplex_localized_isPseudoCoherent
    R U E hE f hf
  obtain ⟨P, α, hbound, hfree, hlocal⟩ :=
    ExtensionStep.exists_localized_finiteFree_comparison M f hM
  let β := (RingedSpace.moduleRestrictionComplexToOpen (Spec R).toRingedSpace U).map
    (sheafComparison R α)
  letI : QuasiIso β :=
    quasiIso_restriction_of_localized_cover R U f hf hc α hlocal
  letI := hfree
  refine ⟨sheafComplex R P,
    RingedSpace.moduleRestrictionToOpenDerivedFactors (Spec R).toRingedSpace U _ ≪≫
      asIso (DerivedCategory.Q.map β) ≪≫
      (RingedSpace.moduleRestrictionToOpenDerivedFactors (Spec R).toRingedSpace U _).symm ≪≫
      Scheme.DerivedQCoh.affineOpenModuleComplexRestrictionIso R U E hE,
    boundedAbove R P hbound, finiteFree R P⟩

/-- Composition of exact derived pullbacks along the specified open immersions. -/
def derivedPullbackCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Scheme.DerivedQCoh.OpenImmersion.exactPullback (f ≫ g)).mapDerivedCategory ≅
      (Scheme.DerivedQCoh.OpenImmersion.exactPullback g).mapDerivedCategory ⋙
        (Scheme.DerivedQCoh.OpenImmersion.exactPullback f).mapDerivedCategory := by
  let e : Scheme.DerivedQCoh.OpenImmersion.exactPullback (f ≫ g) ≅
      (Scheme.DerivedQCoh.OpenImmersion.exactPullback g).comp
        (Scheme.DerivedQCoh.OpenImmersion.exactPullback f) :=
    ObjectProperty.isoMk (exactFunctor _ _)
      (RingedSpace.Hom.pullbackCompIso f.toShHom g.toShHom)
  exact ExactFunctor.MapDerivedCategory.mapIso e ≪≫
    ExactFunctor.MapDerivedCategory.compFunctorIso
      (Scheme.DerivedQCoh.OpenImmersion.exactPullback g)
      (Scheme.DerivedQCoh.OpenImmersion.exactPullback f)

/-- Pullback along the identity, obtained from the ordinary identity comparison. -/
def derivedPullbackIdIso (X : Scheme.{u}) :
    (Scheme.DerivedQCoh.OpenImmersion.exactPullback (𝟙 X)).mapDerivedCategory ≅
      𝟭 (RingedSpace.ModuleDerived X.toRingedSpace) := by
  let e : Scheme.DerivedQCoh.OpenImmersion.exactPullback (𝟙 X) ≅
      ExactFunctor.id X.toRingedSpace.Modules :=
    ObjectProperty.isoMk (exactFunctor _ _) (RingedSpace.Hom.pullbackIdIso X.toRingedSpace)
  exact ExactFunctor.MapDerivedCategory.mapIso e ≪≫
    ExactFunctor.MapDerivedCategory.idFunctorIso _

/-- Equal scheme maps give the same exact derived pullback. -/
def derivedPullbackCongr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    (Scheme.DerivedQCoh.OpenImmersion.exactPullback f).mapDerivedCategory ≅
      (Scheme.DerivedQCoh.OpenImmersion.exactPullback g).mapDerivedCategory := by
  subst g
  exact Iso.refl _

end AffineExtension

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A pseudo-coherent derived module on a quasi-compact open subscheme of an affine scheme is
the derived restriction of a bounded-above complex of finite-free module sheaves on the ambient
scheme. -/
theorem exists_finiteFree_extension {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : RingedSpace.ModuleDerived U.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    ∃ (P : CochainComplex (RingedSpace.Modules X.toRingedSpace) ℤ)
      (e : (Scheme.DerivedQCoh.OpenImmersion.exactPullback j).mapDerivedCategory.obj
        (DerivedCategory.Q.obj P) ≅ E),
      CochainComplex.minus (RingedSpace.Modules X.toRingedSpace) P ∧
        ∀ i, SheafOfModules.IsFiniteFree (P.X i) := by
  classical
  let a := X.isoSpec
  let k := j ≫ a.hom
  let V := k.opensRange
  let e := k.isoOpensRange
  letI : QuasiCompact V.ι := by
    change QuasiCompact k.opensRange.ι
    rw [← k.isoOpensRange_inv_comp]
    infer_instance
  let F := Scheme.DerivedQCoh.OpenImmersion.exactPullback e.inv
  let EV := F.mapDerivedCategory.obj E
  have hEV : RingedSpace.ModuleDerived.IsPseudoCoherent EV :=
    AlgebraicGeometry.tilde.isPseudoCoherent_exactPullback e.inv.toShHom E hE
  obtain ⟨P, eP, hbound, hfree⟩ := AffineExtension.exists_on_spec_open
    (CommRingCat.of Γ(X, ⊤)) V EV hEV
  let A := Scheme.DerivedQCoh.OpenImmersion.exactPullback a.hom
  let PX := (A.obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let D := Scheme.DerivedQCoh.OpenImmersion.exactPullback e.hom
  let back : D.mapDerivedCategory.obj EV ≅ E :=
    ((AffineExtension.derivedPullbackCompIso e.hom e.inv).app E).symm ≪≫
      (AffineExtension.derivedPullbackCongr e.hom_inv_id).app E ≪≫
      (AffineExtension.derivedPullbackIdIso U).app E
  let comp : (Scheme.DerivedQCoh.OpenImmersion.exactPullback j).mapDerivedCategory.obj
      (DerivedCategory.Q.obj PX) ≅ E :=
    (Scheme.DerivedQCoh.OpenImmersion.exactPullback j).mapDerivedCategory.mapIso
      (A.obj.mapDerivedCategoryFactors.app P).symm ≪≫
    ((AffineExtension.derivedPullbackCompIso j a.hom).app
      (DerivedCategory.Q.obj P)).symm ≪≫
    (AffineExtension.derivedPullbackCongr k.isoOpensRange_hom_ι.symm).app
      (DerivedCategory.Q.obj P) ≪≫
    (AffineExtension.derivedPullbackCompIso e.hom V.ι).app (DerivedCategory.Q.obj P) ≪≫
    D.mapDerivedCategory.mapIso eP ≪≫ back
  refine ⟨PX, comp, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hbound
    letI := hn
    exact ⟨n, inferInstance⟩
  · intro i
    letI := hfree i
    let g := RingedSpace.opensRingedSiteHom a.hom.toShHom
    letI : g.base.Final := CategoryTheory.final_of_representablyFlat g.base
    change SheafOfModules.IsFiniteFree (g.modulePullback.obj (P.X i))
    infer_instance

end AlgebraicGeometry.Scheme.ModuleDerived.PseudoCoherent
