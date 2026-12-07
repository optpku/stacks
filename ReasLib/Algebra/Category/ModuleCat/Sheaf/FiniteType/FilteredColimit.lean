module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.Neighborhood
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections

/-!
# Finite-type module sheaves in filtered colimits

On a quasi-compact topological space, finite type forces a filtered colimit of module sheaves to
be reached epimorphically at one stage.  For a diagram of monomorphisms, Mathlib's AB5 API makes
every colimit coprojection monic, so the colimit stabilizes at a stage.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace SheafOfModules.IsFiniteType.FilteredColimit

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}}
variable {𝒪 : TopCat.Sheaf RingCat.{u} X}
variable {I : Type u} [SmallCategory I] [IsFiltered I]
variable (ℱ : I ⥤ SheafOfModules 𝒪)

open TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false in
/-- Near each point, a finite-type colimit is already covered by one stage.
Only finite families of local generators are lifted, and all are transported to a common stage. -/
theorem exists_epi_over {c : Cocone ℱ} (hc : IsColimit c) [c.pt.IsFiniteType]
    (x : X) : ∃ (i : I) (U : Opens X), x ∈ U ∧ Epi ((c.ι.app i).over U) := by
  classical
  let F := c.pt
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  have hxcover : x ∈ iSup q.X := by
    rw [(Opens.coversTop_iff X q.X).1 q.coversTop]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 hxcover
  let W := q.X i
  let σ := q.generators i
  letI := hq.isFiniteType i
  let s (j : σ.I) : F.val.obj (op W) := SheafOfModules.sectionsOverEquiv F W (σ.s j)
  have hlift (j : σ.I) : ∃ (k : I) (V : Opens X) (hV : V ≤ W), x ∈ V ∧
      ∃ t : (ℱ.obj k).val.obj (op V),
        (c.ι.app k).val.app (op V) t = F.val.map (homOfLE hV).op (s j) := by
    let T := SheafOfModules.stalkFunctor 𝒪 x
    have hcT := isColimitOfPreserves (T ⋙ CategoryTheory.forget (ModuleCat (𝒪.presheaf.stalk x))) hc
    obtain ⟨k, a, ha⟩ := Types.jointly_surjective_of_isColimit hcT
      (TopCat.Presheaf.germ F.val.presheaf W x hxi (s j))
    obtain ⟨A, hxA, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (ℱ.obj k).val.presheaf a
    have heq : TopCat.Presheaf.germ F.val.presheaf A x hxA
        ((c.ι.app k).val.app (op A) t) =
        TopCat.Presheaf.germ F.val.presheaf W x hxi (s j) := by
      calc
        _ = ((SheafOfModules.stalkFunctor 𝒪 x).map (c.ι.app k)).hom
            (TopCat.Presheaf.germ (ℱ.obj k).val.presheaf A x hxA t) :=
          (SheafOfModules.stalkFunctor_map_germ (c.ι.app k) A x hxA t).symm
        _ = _ := (congrArg (((SheafOfModules.stalkFunctor 𝒪 x).map
          (c.ι.app k)).hom) ht).trans ha
    obtain ⟨V, hxV, iA, iW, hV⟩ :=
      TopCat.Presheaf.germ_eq F.val.presheaf x hxA hxi _ _ heq
    exact ⟨k, V, leOfHom iW, hxV, (ℱ.obj k).val.map iA.op t,
      (PresheafOfModules.naturality_apply (c.ι.app k).val iA.op t).trans hV⟩
  choose k V hVW hxV t ht using hlift
  letI := Fintype.ofFinite σ.I
  obtain ⟨K, hK⟩ := IsFiltered.sup_objs_exists (Finset.univ.image k)
  have ha (j : σ.I) : Nonempty (k j ⟶ K) := hK (by simp)
  let a (j : σ.I) : k j ⟶ K := (ha j).some
  let U := W ⊓ ⨅ j, V j
  have hxU : x ∈ U := by
    refine ⟨hxi, ?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.2 hxV
  have hUW : U ≤ W := inf_le_left
  have hUV (j : σ.I) : U ≤ V j := inf_le_right.trans (iInf_le _ j)
  let D := SheafOfModules.overMap 𝒪 (homOfLE hUW)
  let η := (SheafOfModules.overMapUnitIso (R := 𝒪) (homOfLE hUW)).symm
  let e := (SheafOfModules.overFunctorMap 𝒪 (homOfLE hUW)).app F
  let π : SheafOfModules.free σ.I ⟶ F.over U :=
    (SheafOfModules.mapFreeIso D σ.I η).hom ≫ D.map σ.π ≫ e.hom
  have hπ (j : σ.I) :
      SheafOfModules.sectionsOverEquiv F U ((F.over U).freeHomEquiv π j) =
        F.val.map (homOfLE hUW).op (s j) := by
    have hι : SheafOfModules.ιFree j ≫ π =
        η.hom ≫ D.map ((F.over W).unitHomEquiv.symm (σ.s j)) ≫ e.hom := by
      dsimp only [π]
      rw [SheafOfModules.ιFree_mapFreeIso_hom_assoc, ← D.map_comp_assoc,
        ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      simp [SheafOfModules.GeneratingSections.π, W, σ]
    change (SheafOfModules.ιFree j ≫ π).val.app (op (Over.mk (𝟙 U)))
      (1 : 𝒪.obj.obj (op U)) = _
    rw [hι]
    change ((F.over W).unitHomEquiv.symm (σ.s j)).val.app
      (op (Over.mk (homOfLE hUW))) (1 : 𝒪.obj.obj (op U)) = _
    rw [← SheafOfModules.unitHomEquiv_apply_coe, Equiv.apply_symm_apply]
    exact (PresheafOfModules.sections_property (σ.s j)
      (Over.homMk (homOfLE hUW) : Over.mk (homOfLE hUW) ⟶ Over.mk (𝟙 W)).op).symm
  let tU (j : σ.I) : ((ℱ.obj K).over U).sections :=
    (SheafOfModules.sectionsOverEquiv (ℱ.obj K) U).symm
      ((ℱ.map (a j)).val.app (op U)
        ((ℱ.obj (k j)).val.map (homOfLE (hUV j)).op (t j)))
  have hfactor : ((ℱ.obj K).over U).freeHomEquiv.symm tU ≫
      (c.ι.app K).over U = π := by
    apply (F.over U).freeHomEquiv.injective
    funext j
    rw [SheafOfModules.freeHomEquiv_comp_apply, Equiv.apply_symm_apply]
    apply (SheafOfModules.sectionsOverEquiv F U).injective
    rw [hπ]
    change (c.ι.app K).val.app (op U)
      (SheafOfModules.sectionsOverEquiv (ℱ.obj K) U (tU j)) = _
    dsimp only [tU]
    rw [Equiv.apply_symm_apply]
    change ((ℱ.map (a j) ≫ c.ι.app K).val.app (op U))
      ((ℱ.obj (k j)).val.map (homOfLE (hUV j)).op (t j)) = _
    rw [c.w (a j)]
    calc
      _ = F.val.map (homOfLE (hUV j)).op
          ((c.ι.app (k j)).val.app (op (V j)) (t j)) :=
        PresheafOfModules.naturality_apply (c.ι.app (k j)).val _ _
      _ = F.val.map (homOfLE (hUV j)).op
          (F.val.map (homOfLE (hVW j)).op (s j)) := congrArg _ (ht j)
      _ = _ := by
        change (F.val.presheaf.map (homOfLE (hUV j)).op)
          (F.val.presheaf.map (homOfLE (hVW j)).op (s j)) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
  haveI : Epi π := by dsimp only [π]; infer_instance
  refine ⟨K, U, hxU, ?_⟩
  exact epi_of_epi_fac hfactor

/-- Epimorphisms of module sheaves can be checked on a covering family of opens. -/
theorem epi_of_over_cover {G F : SheafOfModules 𝒪} (φ : G ⟶ F)
    {A : Type*} (U : A → Opens X) (hU : iSup U = ⊤)
    (hφ : ∀ a, Epi (φ.over (U a))) : Epi φ where
  left_cancellation {N} g h heq := by
    have hi (a : A) : g.over (U a) = h.over (U a) := by
      letI := hφ a
      apply (cancel_epi (φ.over (U a))).mp
      exact congrArg (fun f => f.over (U a)) heq
    apply (SheafOfModules.forget 𝒪 ⋙ PresheafOfModules.toPresheaf 𝒪.obj).map_injective
    apply NatTrans.ext
    funext T
    apply N.isSheaf.hom_ext (((Opens.coversTop_iff X U).2 hU).cover T.unop)
    rintro ⟨Y, b, ⟨a, ⟨d⟩⟩⟩
    have hy : g.val.app (op Y) = h.val.app (op Y) :=
      congrArg (fun k : F.over (U a) ⟶ N.over (U a) =>
        k.val.app (op (Over.mk d))) (hi a)
    change ((PresheafOfModules.toPresheaf 𝒪.obj).map g.val).app T ≫
        N.val.presheaf.map b.op =
      ((PresheafOfModules.toPresheaf 𝒪.obj).map h.val).app T ≫
        N.val.presheaf.map b.op
    calc
      _ = F.val.presheaf.map b.op ≫
          ((PresheafOfModules.toPresheaf 𝒪.obj).map g.val).app (op Y) :=
        (((PresheafOfModules.toPresheaf 𝒪.obj).map g.val).naturality b.op).symm
      _ = F.val.presheaf.map b.op ≫
          ((PresheafOfModules.toPresheaf 𝒪.obj).map h.val).app (op Y) :=
        congrArg (fun k : F.val.obj (op Y) ⟶ N.val.obj (op Y) =>
          F.val.presheaf.map b.op ≫ AddCommGrpCat.ofHom k.hom.toAddMonoidHom) hy
      _ = _ := ((PresheafOfModules.toPresheaf 𝒪.obj).map h.val).naturality b.op

variable [CompactSpace X]

/-- Lemma 17.9.7 (01BB) (1), ringed-space-independent form: if a filtered colimit of module
sheaves on a quasi-compact space is of finite type, then one colimit coprojection is epi. -/
@[stacks 01BB "(1), module-sheaf owner"]
theorem exists_epi_ι [(colimit ℱ).IsFiniteType] :
    ∃ i : I, Epi (colimit.ι ℱ i) := by
  classical
  letI : (colimit.cocone ℱ).pt.IsFiniteType :=
    inferInstanceAs ((colimit ℱ).IsFiniteType)
  have hl (x : X) := exists_epi_over ℱ (colimit.isColimit ℱ) x
  choose i U hx hU using hl
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  obtain ⟨K, hK⟩ := IsFiltered.sup_objs_exists (s.image i)
  have hlocal (x : s) : Epi ((colimit.ι ℱ K).over (U x)) := by
    obtain ⟨a⟩ := hK (Finset.mem_image_of_mem i x.property)
    letI : Epi ((colimit.ι ℱ (i x)).over (U x)) := hU x
    have heq : (ℱ.map a).over (U x) ≫ (colimit.ι ℱ K).over (U x) =
        (colimit.ι ℱ (i x)).over (U x) :=
      congrArg (fun f => f.over (U x)) (colimit.w ℱ a)
    exact epi_of_epi_fac heq
  refine ⟨K, epi_of_over_cover (colimit.ι ℱ K) (fun x : s => U x) ?_ hlocal⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩

/-- Extraction for a specified colimit cocone, rather than only the chosen colimit. -/
theorem exists_epi_app {c : Cocone ℱ} (hc : IsColimit c) [c.pt.IsFiniteType] :
    ∃ i : I, Epi (c.ι.app i) := by
  let e := hc.coconePointUniqueUpToIso (colimit.isColimit ℱ)
  letI : (colimit ℱ).IsFiniteType := SheafOfModules.isFiniteType_of_iso e
  obtain ⟨i, hi⟩ := exists_epi_ι ℱ
  letI := hi
  refine ⟨i, ?_⟩
  have h : c.ι.app i = colimit.ι ℱ i ≫ e.inv := by
    simpa [e] using (IsColimit.comp_coconePointUniqueUpToIso_inv
      hc (colimit.isColimit ℱ) i).symm
  rw [h]
  infer_instance

/-- Lemma 17.9.7 (01BB) (2), ringed-space-independent form: a finite-type filtered colimit
of a diagram of monomorphisms on a quasi-compact space stabilizes at one stage. -/
@[stacks 01BB "(2), module-sheaf owner"]
theorem exists_isIso_ι
    [(colimit ℱ).IsFiniteType]
    [∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (ℱ.map f)] :
    ∃ i : I, IsIso (colimit.ι ℱ i) := by
  letI := SheafOfModules.LargeSite.grothendieck _ 𝒪
  obtain ⟨i, hi⟩ := exists_epi_ι ℱ
  letI := hi
  letI : Mono (colimit.ι ℱ i) := (colimit.isColimit ℱ).mono_ι_app_of_isFiltered i
  exact ⟨i, isIso_of_mono_of_epi _⟩

end SheafOfModules.IsFiniteType.FilteredColimit
