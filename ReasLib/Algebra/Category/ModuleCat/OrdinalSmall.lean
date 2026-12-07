module

public import ReasLib.Algebra.Category.ModuleCat.Factorization
public import ReasLib.Algebra.Category.ModuleCat.FilteredColimit.Mono
public import ReasLib.CategoryTheory.Limits.Colimit.Representable
public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall
public import ReasLib.SetTheory.Ordinal.Cofinality
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinal-small modules

This leaf specializes ordinal smallness to monomorphism diagrams in `ModuleCat`.  The source is a
bundled module, and its submodule lattice supplies the cardinal bound controlling stabilization
of the inverse-image submodules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace ModuleCat.OrdinalSmall

variable {R : Type u} [Ring R]

/-- The inverse image in `M` of the range of the `j`th coprojection into the colimit. -/
noncomputable def stagePreimage {α : Ordinal.{max u v}}
    (B : α.ToType ⥤ ModuleCat.{max u v} R)
    {M : ModuleCat.{max u v} R} (f : M ⟶ colimit B) (j : α.ToType) :
    Submodule R M :=
  Factorization.preimage (colimit.ι B j) f

/-- An element belongs to a stage preimage exactly when its image has a representative at that
stage. -/
@[simp]
theorem mem_stagePreimage_iff {α : Ordinal.{max u v}}
    (B : α.ToType ⥤ ModuleCat.{max u v} R)
    {M : ModuleCat.{max u v} R} (f : M ⟶ colimit B) (j : α.ToType) (x : M) :
    x ∈ stagePreimage B f j ↔ f.hom x ∈ LinearMap.range (colimit.ι B j).hom := by
  rfl

/-- The stage preimages form a monotone family of submodules. -/
theorem stagePreimage_monotone {α : Ordinal.{max u v}}
    (B : α.ToType ⥤ ModuleCat.{max u v} R) {M : ModuleCat.{max u v} R}
    (f : M ⟶ colimit B) :
    Monotone (stagePreimage B f) := by
  intro i j hij x hx
  obtain ⟨y, hy⟩ := (mem_stagePreimage_iff B f i x).mp hx
  apply (mem_stagePreimage_iff B f j x).mpr
  refine ⟨(B.map (homOfLE hij)).hom y, ?_⟩
  change (B.map (homOfLE hij) ≫ colimit.ι B j).hom y = f.hom x
  rw [colimit.w]
  exact hy

-- Use the explicit filtered colimit cocone: the ring and module universes need not coincide.
set_option backward.isDefEq.respectTransparency false in
private theorem forget_preservesColimit {α : Ordinal.{max u v}} [Nonempty α.ToType]
    (B : α.ToType ⥤ ModuleCat.{max u v} R) :
    PreservesColimit B (forget (ModuleCat.{max u v} R)) := by
  apply preservesColimit_of_preserves_colimit_cocone
    (ModuleCat.FilteredColimits.colimitCoconeIsColimit B)
  exact Types.TypeMax.colimitCoconeIsColimit (B ⋙ forget (ModuleCat.{max u v} R))

/-- Every element of the source belongs to some stage preimage for a nonempty ordinal diagram. -/
theorem mem_some_stagePreimage {α : Ordinal.{max u v}} [Nonempty α.ToType]
    (B : α.ToType ⥤ ModuleCat.{max u v} R) {M : ModuleCat.{max u v} R}
    (f : M ⟶ colimit B) (x : M) :
    ∃ j : α.ToType, x ∈ stagePreimage B f j := by
  letI := forget_preservesColimit B
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (ModuleCat.{max u v} R)) (colimit.isColimit B)) (f.hom x)
  exact ⟨j, (mem_stagePreimage_iff B f j x).mpr ⟨y, hy⟩⟩

/-- If `M` has fewer submodules than `α.cof`, one stage preimage of every map to an
`α`-colimit is already all of `M`. -/
theorem exists_stagePreimage_eq_top
    {α : Ordinal.{max u v}} (B : α.ToType ⥤ ModuleCat.{max u v} R)
    {M : ModuleCat.{max u v} R}
    (f : M ⟶ colimit B) (hM : Cardinal.mk (Submodule R M) < α.cof) :
    ∃ j : α.ToType, stagePreimage B f j = ⊤ := by
  classical
  let S := Set.range (stagePreimage B f)
  choose j hj using fun s : S => s.property
  have hS : Cardinal.mk S < α.cof :=
    lt_of_le_of_lt (Cardinal.mk_le_of_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : S → Submodule R M))) hM
  have hb : (⨆ s : S, (j s).toOrd.1) < α :=
    Ordinal.iSup_lt_of_lt_cof hS (fun s => (j s).toOrd.2)
  let k : α.ToType := Ordinal.ToType.mk ⟨⨆ s : S, (j s).toOrd.1, hb⟩
  have hk (s : S) : j s ≤ k := by
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change (j s).toOrd ≤ Ordinal.ToType.mk.symm k
    simp only [k, OrderIso.symm_apply_apply]
    exact Ordinal.le_iSup (fun s : S => (j s).toOrd.1) s
  letI : Nonempty α.ToType := ⟨k⟩
  refine ⟨k, top_unique ?_⟩
  intro x _
  obtain ⟨i, hi⟩ := mem_some_stagePreimage B f x
  let s : S := ⟨stagePreimage B f i, ⟨i, rfl⟩⟩
  have hs := stagePreimage_monotone B f (hk s)
  rw [hj s] at hs
  exact hs hi

/-- Coprojections of an ordinal diagram of injective module maps are injective. -/
theorem colimit_ι_injective {α : Ordinal.{max u v}} [Nonempty α.ToType]
    (B : α.ToType ⥤ ModuleCat.{max u v} R)
    (hB : (MorphismProperty.monomorphisms (ModuleCat.{max u v} R)).IsOrdinalDiagram B)
    (j : α.ToType) : Function.Injective (colimit.ι B j).hom := by
  letI := forget_preservesColimit B
  intro x y h
  obtain ⟨k, a, b, hab⟩ := (Types.FilteredColimit.isColimit_eq_iff
    (B ⋙ forget (ModuleCat.{max u v} R))
    (isColimitOfPreserves (forget (ModuleCat.{max u v} R)) (colimit.isColimit B))).mp h
  have hab' : (B.map a).hom x = (B.map a).hom y := by
    simpa only [Functor.comp_map, ConcreteCategory.forget_map_eq_ofHom,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Subsingleton.elim b a] using! hab
  exact (ModuleCat.mono_iff_injective (B.map a)).mp (hB a) hab'

private theorem comparison_ι_apply {α : Ordinal.{max u v}}
    (M : ModuleCat.{max u v} R) (B : α.ToType ⥤ ModuleCat.{max u v} R)
    (j : α.ToType) (g : M ⟶ B.obj j) :
    colimit.post B (coyoneda.obj (op M))
      (colimit.ι (B ⋙ coyoneda.obj (op M)) j g) = g ≫ colimit.ι B j := by
  exact ConcreteCategory.congr_hom (colimit.ι_post B (coyoneda.obj (op M)) j) g

/-- The Hom-colimit comparison for a nonempty ordinal diagram of monomorphisms of modules is
injective. -/
theorem injective {α : Ordinal.{max u v}} [Nonempty α.ToType]
    (M : ModuleCat.{max u v} R) (B : α.ToType ⥤ ModuleCat.{max u v} R)
    (hB : (MorphismProperty.monomorphisms (ModuleCat.{max u v} R)).IsOrdinalDiagram B) :
    Function.Injective (colimit.post B (coyoneda.obj (op M))) := by
  intro x y h
  obtain ⟨i, g, rfl⟩ := Types.jointly_surjective' x
  obtain ⟨j, g', rfl⟩ := Types.jointly_surjective' y
  rw [comparison_ι_apply, comparison_ι_apply] at h
  let k := max i j
  let a : i ⟶ k := homOfLE (le_max_left i j)
  let b : j ⟶ k := homOfLE (le_max_right i j)
  haveI : Mono (colimit.ι B k) :=
    (ModuleCat.mono_iff_injective _).mpr (colimit_ι_injective B hB k)
  apply (Types.FilteredColimit.colimit_eq_iff _).mpr
  refine ⟨k, a, b, ?_⟩
  change g ≫ B.map a = g' ≫ B.map b
  apply (cancel_mono (colimit.ι B k)).mp
  simpa only [Category.assoc, colimit.w] using h

/-- If the submodule lattice of `M` is smaller than `α.cof`, the Hom-colimit comparison for
every mono `α`-diagram is surjective. -/
theorem surjective
    {α : Ordinal.{max u v}} (M : ModuleCat.{max u v} R)
    (hM : Cardinal.mk (Submodule R M) < α.cof)
    (B : α.ToType ⥤ ModuleCat.{max u v} R)
    (hB : (MorphismProperty.monomorphisms (ModuleCat.{max u v} R)).IsOrdinalDiagram B) :
    Function.Surjective (colimit.post B (coyoneda.obj (op M))) := by
  classical
  haveI : Nonempty α.ToType := Ordinal.nonempty_toType_iff.mpr (by
    intro h
    subst α
    simpa using hM)
  intro f
  obtain ⟨j, hj⟩ := exists_stagePreimage_eq_top B f hM
  have hf (x : M) : f.hom x ∈ LinearMap.range (colimit.ι B j).hom := by
    apply (mem_stagePreimage_iff B f j x).mp
    rw [hj]
    trivial
  let e := LinearEquiv.ofInjective (colimit.ι B j).hom (colimit_ι_injective B hB j)
  let g : M ⟶ B.obj j := ModuleCat.ofHom
    (e.symm.toLinearMap.comp (f.hom.codRestrict _ hf))
  refine ⟨colimit.ι (B ⋙ coyoneda.obj (op M)) j g, ?_⟩
  rw [comparison_ι_apply]
  change g ≫ colimit.ι B j = f
  ext x
  exact LinearEquiv.ofInjective_symm_apply (colimit.ι B j).hom
    (h := colimit_ι_injective B hB j) ⟨f.hom x, hf x⟩

/-- If the submodule lattice of `M` is smaller than `α.cof`, the Hom-colimit comparison for
every mono `α`-diagram is bijective. -/
@[stacks 05NT "Hom-colimit comparison"]
theorem bijective
    {α : Ordinal.{max u v}} (M : ModuleCat.{max u v} R)
    (hM : Cardinal.mk (Submodule R M) < α.cof)
    (B : α.ToType ⥤ ModuleCat.{max u v} R)
    (hB : (MorphismProperty.monomorphisms (ModuleCat.{max u v} R)).IsOrdinalDiagram B) :
    Function.Bijective (colimit.post B (coyoneda.obj (op M))) := by
  haveI : Nonempty α.ToType := Ordinal.nonempty_toType_iff.mpr (by
    intro h
    subst α
    simpa using hM)
  exact ⟨injective M B hB, surjective M hM B hB⟩

/-- `HasCardinalLT` form of ordinal smallness of a module relative to monomorphisms. -/
theorem monomorphisms_of_hasCardinalLT_cof (M : ModuleCat.{max u v} R)
    (α : Ordinal.{max u v})
    (hM : HasCardinalLT (Submodule R M) α.cof) :
    (MorphismProperty.monomorphisms (ModuleCat.{max u v} R)).IsOrdinalSmall M α := by
  intro B hB
  have hM' : Cardinal.mk (Submodule R M) < α.cof :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).mp hM
  haveI : IsIso (colimit.post B (coyoneda.obj (op M))) :=
    (isIso_iff_bijective _).mpr (bijective M hM' B hB)
  exact preservesColimit_of_isIso_post (coyoneda.obj (op M)) B

/-- A module is ordinal-small relative to monomorphisms whenever its submodule lattice is smaller
than the cofinality of the indexing ordinal. In `ModuleCat`,
monomorphisms are precisely injective linear maps. -/
@[stacks 05NT]
theorem monomorphisms_of_submodule_lt_cof (M : ModuleCat.{max u v} R)
    (α : Ordinal.{max u v})
    (hM : Cardinal.mk (Submodule R M) < α.cof) :
    (MorphismProperty.monomorphisms (ModuleCat.{max u v} R)).IsOrdinalSmall M α := by
  exact monomorphisms_of_hasCardinalLT_cof M α
    ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr hM)

end ModuleCat.OrdinalSmall
