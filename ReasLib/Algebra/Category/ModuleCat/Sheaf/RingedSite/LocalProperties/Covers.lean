module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalProperties

/-!
# Cover Criteria for Local Properties of Sheaves of Modules

These criteria use `GrothendieckTopology.CoversTop`, so no chosen terminal
object is exposed in the API.  The statements are valid for an arbitrary
sheaf of rings and split each source equivalence into independently reusable
local and global forms.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w t

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-! The only change of site needed below is the iterated-slice equivalence.
Transporting a coproduct through an equivalence needs weak sheafification only. -/

private noncomputable def coverMapFreeIso
    {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (e : SheafOfModules.{w} R ≌ SheafOfModules.{w} S)
    (η : unit S ≅ e.functor.obj (unit R)) (A : Type w) :
    free (R := S) A ≅ e.functor.obj (free (R := R) A) :=
  (isColimitFreeCofan A).coconePointsIsoOfNatIso
    (isColimitOfPreserves e.functor (isColimitFreeCofan A))
    (Discrete.natIso fun _ ↦ η)

private noncomputable def coverMapGenerators
    {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (G : M.GeneratingSections)
    (e : SheafOfModules.{w} R ≌ SheafOfModules.{w} S)
    (η : unit S ≅ e.functor.obj (unit R)) :
    (e.functor.obj M).GeneratingSections where
  I := G.I
  s := (e.functor.obj M).freeHomEquiv ((coverMapFreeIso e η G.I).hom ≫ e.functor.map G.π)
  epi := by
    simp only [Equiv.symm_apply_apply]
    infer_instance

omit [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem coverMapGenerators_isIso
    {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (G : M.GeneratingSections) [IsIso G.π]
    (e : SheafOfModules.{w} R ≌ SheafOfModules.{w} S)
    (η : unit S ≅ e.functor.obj (unit R)) :
    IsIso (coverMapGenerators G e η).π := by
  dsimp only [coverMapGenerators, GeneratingSections.π]
  simp only [Equiv.symm_apply_apply]
  infer_instance

private noncomputable def coverMapPresentation
    {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (P : M.Presentation)
    (e : SheafOfModules.{w} R ≌ SheafOfModules.{w} S)
    (η : unit S ≅ e.functor.obj (unit R)) :
    (e.functor.obj M).Presentation where
  generators := coverMapGenerators P.generators e η
  relations := (coverMapGenerators P.relations e η).ofEpi
    ((PreservesKernel.iso e.functor P.generators.π) ≪≫
      kernel.mapIso (e.functor.map P.generators.π) (coverMapGenerators P.generators e η).π
        (coverMapFreeIso e η P.generators.I).symm (Iso.refl _) (by
          dsimp only [coverMapGenerators, GeneratingSections.π]
          simp only [Equiv.symm_apply_apply, Iso.symm_hom, Iso.refl_hom,
            Category.comp_id, Iso.inv_hom_id_assoc])).hom

private noncomputable def coverIsoPresentation
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M N : SheafOfModules.{w} R} (P : M.Presentation) (f : M ≅ N) : N.Presentation where
  generators := P.generators.ofEpi f.hom
  relations := P.relations.ofEpi
    ((kernelCompMono P.generators.π f.hom).symm ≪≫
      kernelIsoOfEq (GeneratingSections.ofEpi_π P.generators f.hom).symm).hom

private noncomputable def coverSliceEquivalence (U : C) (V : Over U) :
    SheafOfModules.{w} (R.over V.left) ≌ SheafOfModules.{w} ((R.over U).over V) :=
  pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv V)
    (𝟙 _) (𝟙 _) (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)

omit [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem coverTopIdentity (U : C) :
    (J.over U).CoversTop (fun _ : PUnit.{t + 1} ↦ Over.mk (𝟙 U)) := by
  intro V
  apply (J.over U).covering_of_eq_top
  apply top_unique
  intro W f hf
  exact ⟨PUnit.unit, ⟨Over.homMk W.hom (by exact Category.comp_id _)⟩⟩

private noncomputable def coverLiftGeneratorsData
    {M : SheafOfModules.{w} R} (U : C) (G : (M.over U).GeneratingSections)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    (M.over U).LocalGeneratorsData.{max u v} where
  I := PUnit.{max u v + 1}
  X := fun _ ↦ Over.mk (𝟙 U)
  coversTop := coverTopIdentity _
  generators _ := coverMapGenerators G
    (coverSliceEquivalence U (Over.mk (𝟙 U))) (Iso.refl _)

private noncomputable def coverFlattenGenerators
    {M : SheafOfModules.{w} R} (U : C) (V : Over U)
    [HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (G : ((M.over U).over V).GeneratingSections) :
    (M.over V.left).GeneratingSections :=
  let e := coverSliceEquivalence (R := R) U V
  (coverMapGenerators G e.symm (Iso.refl _)).ofEpi
    (e.fullyFaithfulFunctor.preimageIso
      (by exact e.counitIso.app ((M.over U).over V))).hom

private theorem coverFlattenGenerators_isIso
    {M : SheafOfModules.{w} R} (U : C) (V : Over U)
    [HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (G : ((M.over U).over V).GeneratingSections) [IsIso G.π] :
    IsIso (coverFlattenGenerators U V G).π := by
  dsimp only [coverFlattenGenerators]
  rw [GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso'
    (coverMapGenerators_isIso G (coverSliceEquivalence U V).symm (Iso.refl _))
    (Iso.isIso_hom _)

private noncomputable def coverBindGeneratorsData
    [∀ U : C, ∀ V : Over U,
      HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ U : C, ∀ V : Over U,
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} {I : Type u} (X : I → C) (hX : J.CoversTop X)
    (q : ∀ i : I, (M.over (X i)).LocalGeneratorsData.{max u v}) :
    M.LocalGeneratorsData.{max u v} where
  I := (i : I) × (q i).I
  X ij := ((q ij.1).X ij.2).left
  coversTop := hX.over (fun i ↦ (q i).coversTop)
  generators ij := coverFlattenGenerators (X ij.1) ((q ij.1).X ij.2) ((q ij.1).generators ij.2)

private noncomputable def coverLiftQuasicoherentData
    {M : SheafOfModules.{w} R} (U : C) (P : (M.over U).Presentation)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    (M.over U).QuasicoherentData.{max u v} where
  I := PUnit.{max u v + 1}
  X := fun _ ↦ Over.mk (𝟙 U)
  coversTop := coverTopIdentity _
  presentation _ := coverMapPresentation P
    (coverSliceEquivalence U (Over.mk (𝟙 U))) (Iso.refl _)

private noncomputable def coverBindQuasicoherentData
    [∀ U : C, ∀ V : Over U,
      HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ U : C, ∀ V : Over U,
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} {I : Type u} (X : I → C) (hX : J.CoversTop X)
    (q : ∀ i : I, (M.over (X i)).QuasicoherentData.{max u v}) :
    M.QuasicoherentData.{max u v} where
  I := (i : I) × (q i).I
  X ij := ((q ij.1).X ij.2).left
  coversTop := hX.over (fun i ↦ (q i).coversTop)
  presentation ij :=
    let e := coverSliceEquivalence (R := R) (X ij.1) ((q ij.1).X ij.2)
    coverIsoPresentation
      (coverMapPresentation ((q ij.1).presentation ij.2) e.symm (Iso.refl _))
      (e.fullyFaithfulFunctor.preimageIso
        (by exact e.counitIso.app ((M.over (X ij.1)).over ((q ij.1).X ij.2))))

namespace IsLocallyFree

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Local freeness can be checked after restriction to the members of one cover of the top. -/
@[stacks 03DN "(1, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) :
    M.IsLocallyFree ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, (M.over (X i)).IsLocallyFree := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_isLocallyFreeData
    letI := hq
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    let d := coverLiftGeneratorsData (q.X i) (q.generators i)
    haveI : d.IsLocallyFreeData := ⟨fun _ ↦ coverMapGenerators_isIso _ _ _⟩
    exact d.isLocallyFree
  · rintro ⟨I, X, hX, h⟩
    choose q hq using fun i ↦ (h i).exists_isLocallyFreeData
    letI := hq
    let d := coverBindGeneratorsData X hX q
    haveI : d.IsLocallyFreeData :=
      ⟨fun ij ↦ coverFlattenGenerators_isIso _ _ _⟩
    exact d.isLocallyFree

end Local

/-- Local freeness is equivalent to freeness on the members of one cover of the top. -/
@[stacks 03DN "(1, free)"]
theorem iff_existsFreeCover
    (M : SheafOfModules.{w} R) :
    M.IsLocallyFree ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.IsFree (M.over (X i)) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_isLocallyFreeData
    letI := hq
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    exact ⟨⟨(q.generators i).I, ⟨(asIso (q.generators i).π).symm⟩⟩⟩
  · rintro ⟨I, X, hX, h⟩
    choose A hA using fun i ↦ (h i).exists_iso_free
    let e (i : I) := (hA i).some
    let q : M.LocalGeneratorsData.{u} :=
      { I := I
        X := X
        coversTop := hX
        generators i :=
          { I := A i
            s := (M.over (X i)).freeHomEquiv (e i).inv
            epi := by simpa using (inferInstance : Epi (e i).inv) } }
    refine ⟨q, ⟨?_⟩⟩
    change ∀ i : I, IsIso ((M.over (X i)).freeHomEquiv.symm
      ((M.over (X i)).freeHomEquiv (e i).inv))
    intro i
    simpa only [Equiv.symm_apply_apply] using (e i).isIso_inv

end IsLocallyFree

namespace IsFiniteLocallyFree

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Finite local freeness can be checked after restriction to the members of one cover of the
top. -/
@[stacks 03DN "(2, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) :
    IsFiniteLocallyFree M ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, IsFiniteLocallyFree (M.over (X i)) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq, hfin⟩ := h.exists_data
    letI := hq
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    let d := coverLiftGeneratorsData (q.X i) (q.generators i)
    letI := hfin.isFiniteType i
    exact ⟨d, ⟨fun _ ↦ coverMapGenerators_isIso _ _ _⟩,
      ⟨fun _ ↦ ⟨inferInstanceAs (Finite (q.generators i).I)⟩⟩⟩
  · rintro ⟨I, X, hX, h⟩
    choose q hq hfin using fun i ↦ (h i).exists_data
    letI := hq
    let d := coverBindGeneratorsData X hX q
    haveI : d.IsLocallyFreeData :=
      ⟨fun ij ↦ coverFlattenGenerators_isIso _ _ _⟩
    refine ⟨d.shrink, inferInstance, ⟨fun i ↦ ?_⟩⟩
    let ij := i.2.choose
    exact ⟨(hfin ij.1).isFiniteType ij.2 |>.finite⟩

end Local

/-- Finite local freeness is equivalent to finite freeness on the members of one cover of the
top. -/
@[stacks 03DN "(2, finite free)"]
theorem iff_existsFiniteFreeCover
    (M : SheafOfModules.{w} R) :
    IsFiniteLocallyFree M ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.IsFiniteFree (M.over (X i)) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq, hfin⟩ := h.exists_data
    letI := hq
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    letI := hfin.isFiniteType i
    exact ⟨⟨(q.generators i).I, inferInstance, ⟨(asIso (q.generators i).π).symm⟩⟩⟩
  · rintro ⟨I, X, hX, h⟩
    choose A hfin hA using fun i ↦ (h i).exists_iso_free
    let e (i : I) := (hA i).some
    let q : M.LocalGeneratorsData.{u} :=
      { I := I
        X := X
        coversTop := hX
        generators i :=
          { I := A i
            s := (M.over (X i)).freeHomEquiv (e i).inv
            epi := by simpa using (inferInstance : Epi (e i).inv) } }
    refine ⟨q, ⟨?_⟩, ⟨fun i ↦ ⟨hfin i⟩⟩⟩
    change ∀ i : I, IsIso ((M.over (X i)).freeHomEquiv.symm
      ((M.over (X i)).freeHomEquiv (e i).inv))
    intro i
    simpa only [Equiv.symm_apply_apply] using (e i).isIso_inv

end IsFiniteLocallyFree

namespace IsLocallyGeneratedBySections

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Local generation can be checked after restriction to the members of one cover of the top. -/
@[stacks 03DN "(3, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) :
    IsLocallyGeneratedBySections M ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, IsLocallyGeneratedBySections (M.over (X i)) := by
  classical
  constructor
  · rintro ⟨q⟩
    exact ⟨q.I, q.X, q.coversTop, fun i ↦ ⟨coverLiftGeneratorsData (q.X i) (q.generators i)⟩⟩
  · rintro ⟨I, X, hX, h⟩
    exact ⟨(coverBindGeneratorsData X hX (fun i ↦ (h i).some)).shrink⟩

end Local

/-- Local generation is equivalent to global generation on the members of one cover of the
top. -/
@[stacks 03DN "(3, global)"]
theorem iff_existsGloballyGeneratedCover
    (M : SheafOfModules.{w} R) :
    IsLocallyGeneratedBySections M ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.IsGloballyGenerated (M.over (X i)) := by
  classical
  constructor
  · rintro ⟨q⟩
    exact ⟨q.I, q.X, q.coversTop, fun i ↦ ⟨q.generators i⟩⟩
  · rintro ⟨I, X, hX, h⟩
    exact ⟨{ I := I, X := X, coversTop := hX, generators i := (h i).some }⟩

end IsLocallyGeneratedBySections

namespace IsLocallyGeneratedBy

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Local generation by `r` sections can be checked after restriction to the members of one
cover of the top. -/
@[stacks 03DN "(4, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) (r : ℕ) :
    IsLocallyGeneratedBy M r ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, IsLocallyGeneratedBy (M.over (X i)) r := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_data
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    obtain ⟨π, hπ⟩ := (hq i).exists_epi
    let G : (M.over (q.X i)).GeneratingSections :=
      { I := ULift.{w} (Fin r)
        s := (M.over (q.X i)).freeHomEquiv π
        epi := by simpa using hπ }
    let d := coverLiftGeneratorsData (q.X i) G
    exact ⟨d, fun j ↦ isGeneratedBy_of_generatingSections_equiv_ulift_fin
      (σ := d.generators j) (Equiv.refl _)⟩
  · rintro ⟨I, X, hX, h⟩
    choose q hq using fun i ↦ (h i).exists_data
    let d := coverBindGeneratorsData X hX q
    refine ⟨d.shrink, fun i ↦ ?_⟩
    let ij := i.2.choose
    obtain ⟨π, hπ⟩ := (hq ij.1 ij.2).exists_epi
    let G : ((M.over (X ij.1)).over ((q ij.1).X ij.2)).GeneratingSections :=
      { I := ULift.{w} (Fin r)
        s := freeHomEquiv _ π
        epi := by simpa using hπ }
    exact isGeneratedBy_of_generatingSections_equiv_ulift_fin
      (σ := coverFlattenGenerators (X ij.1) ((q ij.1).X ij.2) G) (Equiv.refl _)

end Local

/-- Local generation by `r` sections is equivalent to generation by `r` global sections on the
members of one cover of the top. -/
@[stacks 03DN "(4, global)"]
theorem iff_existsGeneratedByCover
    (M : SheafOfModules.{w} R) (r : ℕ) :
    IsLocallyGeneratedBy M r ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.IsGeneratedBy (M.over (X i)) r := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_data
    exact ⟨q.I, q.X, q.coversTop, hq⟩
  · rintro ⟨I, X, hX, h⟩
    choose π hπ using fun i ↦ (h i).exists_epi
    let q : M.LocalGeneratorsData.{u} :=
      { I := I
        X := X
        coversTop := hX
        generators i :=
          { I := ULift.{w} (Fin r)
            s := (M.over (X i)).freeHomEquiv (π i)
            epi := by simpa using hπ i } }
    exact ⟨q, h⟩

end IsLocallyGeneratedBy

namespace IsFiniteType

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Finite type can be checked after restriction to the members of one cover of the top. -/
@[stacks 03DN "(5, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) :
    M.IsFiniteType ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, (M.over (X i)).IsFiniteType := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_localGeneratorsData
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    letI := hq.isFiniteType i
    exact ⟨coverLiftGeneratorsData (q.X i) (q.generators i),
      ⟨fun _ ↦ ⟨inferInstanceAs (Finite (q.generators i).I)⟩⟩⟩
  · rintro ⟨I, X, hX, h⟩
    choose q hq using fun i ↦ (h i).exists_localGeneratorsData
    let d := coverBindGeneratorsData X hX q
    refine ⟨d.shrink, ⟨fun i ↦ ?_⟩⟩
    let ij := i.2.choose
    exact ⟨(hq ij.1).isFiniteType ij.2 |>.finite⟩

end Local

/-- Finite type is equivalent to finite global generation on the members of one cover of the
top. -/
@[stacks 03DN "(5, global)"]
theorem iff_existsFiniteGloballyGeneratedCover
    (M : SheafOfModules.{w} R) :
    M.IsFiniteType ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.IsFiniteGloballyGenerated (M.over (X i)) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_localGeneratorsData
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    exact (isFiniteGloballyGenerated_iff_nonempty_finiteGeneratingSections _).mpr
      ⟨⟨q.generators i, hq.isFiniteType i⟩⟩
  · rintro ⟨I, X, hX, h⟩
    let σ (i : I) :=
      ((isFiniteGloballyGenerated_iff_nonempty_finiteGeneratingSections _).mp (h i)).some
    let q : M.LocalGeneratorsData.{u} :=
      { I := I, X := X, coversTop := hX, generators i := (σ i).val }
    exact ⟨q, ⟨fun i ↦ (σ i).property⟩⟩

end IsFiniteType

namespace IsQuasicoherent

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Quasi-coherence can be checked after restriction to the members of one cover of the top. -/
@[stacks 03DN "(6, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) :
    M.IsQuasicoherent ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, (M.over (X i)).IsQuasicoherent := by
  classical
  constructor
  · intro h
    obtain ⟨q⟩ := h.nonempty_quasicoherentData
    exact ⟨q.I, q.X, q.coversTop, fun i ↦
      (coverLiftQuasicoherentData (q.X i) (q.presentation i)).isQuasicoherent⟩
  · rintro ⟨I, X, hX, h⟩
    exact (coverBindQuasicoherentData X hX
      (fun i ↦ (h i).nonempty_quasicoherentData.some)).isQuasicoherent

end Local

/-- Quasi-coherence is equivalent to a global presentation on every member of one cover of the
top. -/
@[stacks 03DN "(6, presentation)"]
theorem iff_existsPresentationCover
    (M : SheafOfModules.{w} R) :
    M.IsQuasicoherent ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.HasGlobalPresentation (M.over (X i)) := by
  classical
  constructor
  · intro h
    obtain ⟨q⟩ := h.nonempty_quasicoherentData
    exact ⟨q.I, q.X, q.coversTop, fun i ↦ ⟨q.presentation i⟩⟩
  · rintro ⟨I, X, hX, h⟩
    exact ⟨⟨{ I := I, X := X, coversTop := hX, presentation i := (h i).some }⟩⟩

end IsQuasicoherent

namespace IsFinitePresentation

section Local

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Finite presentation can be checked after restriction to the members of one cover of the
top. -/
@[stacks 03DN "(7, local)"]
theorem iff_existsCover
    (M : SheafOfModules.{w} R) :
    M.IsFinitePresentation ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, (M.over (X i)).IsFinitePresentation := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_quasicoherentData
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    letI := hq.isFinite_presentation i
    exact ⟨coverLiftQuasicoherentData (q.X i) (q.presentation i),
      ⟨fun _ ↦ ⟨⟨inferInstanceAs (Finite (q.presentation i).generators.I)⟩,
        ⟨inferInstanceAs (Finite (q.presentation i).relations.I)⟩⟩⟩⟩
  · rintro ⟨I, X, hX, h⟩
    choose q hq using fun i ↦ (h i).exists_quasicoherentData
    let d := coverBindQuasicoherentData X hX q
    refine ⟨d.shrink, ⟨fun i ↦ ?_⟩⟩
    let ij := i.2.choose
    letI := (hq ij.1).isFinite_presentation ij.2
    exact ⟨⟨inferInstanceAs (Finite ((q ij.1).presentation ij.2).generators.I)⟩,
      ⟨inferInstanceAs (Finite ((q ij.1).presentation ij.2).relations.I)⟩⟩

end Local

/-- Finite presentation is equivalent to a finite global presentation on every member of one
cover of the top. -/
@[stacks 03DN "(7, presentation)"]
theorem iff_existsFinitePresentationCover
    (M : SheafOfModules.{w} R) :
    M.IsFinitePresentation ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, SheafOfModules.HasFiniteGlobalPresentation (M.over (X i)) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_quasicoherentData
    exact ⟨q.I, q.X, q.coversTop, fun i ↦ ⟨⟨q.presentation i, hq.isFinite_presentation i⟩⟩⟩
  · rintro ⟨I, X, hX, h⟩
    let P (i : I) := (h i).some
    let q : M.QuasicoherentData.{u} :=
      { I := I, X := X, coversTop := hX, presentation i := (P i).val }
    exact ⟨q, ⟨fun i ↦ (P i).property⟩⟩

end IsFinitePresentation

section Coherence

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U, ∀ W : Over V,
  HasWeakSheafify (((J.over U).over V).over W) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U, ∀ W : Over V,
  (((J.over U).over V).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Coherence can be checked after restriction to the members of one cover of the top. -/
@[stacks 03DN "(8)"]
theorem IsCoherent.iff_existsCover
    (M : SheafOfModules.{w} R) :
    IsCoherent M ↔
      ∃ (I : Type u) (X : I → C), J.CoversTop X ∧
        ∀ i : I, IsCoherent (M.over (X i)) := sorry

end Coherence

end SheafOfModules.RingedSite
