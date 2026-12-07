module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration.Small
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Smallness of cardinal-generated quasi-coherent modules

Cardinal-generated quasi-coherent modules on a scheme form an essentially small
object property relative to the universe of the scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- Cardinal-generated quasi-coherent modules on a scheme `X : Scheme.{u}` form an object
property that is essentially small relative to the universe `u` of `X`. -/
instance isKappaGenerated_essentiallySmall (X : Scheme.{u}) (κ : Cardinal.{u}) :
    ObjectProperty.EssentiallySmall.{u}
      (fun E : X.QCoh => E.obj.IsKappaGenerated κ) := by
  let P : ObjectProperty X.QCoh := fun E => E.obj.IsKappaGenerated κ
  have h_map : ObjectProperty.EssentiallySmall.{u} (P.map (inclusion X)) := by
    exact @ObjectProperty.EssentiallySmall.of_le.{u, u, u + 1}
      X.Modules inferInstance (P.map (inclusion X))
      (fun M : X.Modules => M.IsKappaGenerated κ)
      (SheafOfModules.IsKappaGenerated.essentiallySmall (R := X.ringCatSheaf) κ)
      (by
        rintro M ⟨E, hE, ⟨e⟩⟩
        exact (SheafOfModules.isKappaGenerated_iff_of_iso e κ).mp hE)
  have h_fiber : ∀ M : X.Modules,
      ObjectProperty.EssentiallySmall.{u}
        (P ⊓ fun E => Nonempty ((inclusion X).obj E ≅ M)) := by
    intro M
    by_cases hM : ∃ E : X.QCoh,
        E.obj.IsKappaGenerated κ ∧ Nonempty ((inclusion X).obj E ≅ M)
    · obtain ⟨E, hE, ⟨e⟩⟩ := hM
      refine ⟨ObjectProperty.ofObj (fun _ : Unit => E), inferInstance, ?_⟩
      rintro E' ⟨hE', ⟨e'⟩⟩
      refine ⟨E, ⟨()⟩, ⟨?_⟩⟩
      exact (inclusion X).preimageIso (e' ≪≫ e.symm)
    · have hsmall : ObjectProperty.Small.{u} (⊥ : ObjectProperty X.QCoh) := by
        let f : Subtype (⊥ : ObjectProperty X.QCoh) → PEmpty.{u + 1} :=
          fun x ↦ x.property.elim
        exact small_of_injective (α := Subtype (⊥ : ObjectProperty X.QCoh))
          (β := PEmpty.{u + 1}) (f := f) (by
            intro x y _
            exact x.property.elim)
      refine ⟨⊥, hsmall, ?_⟩
      rintro E ⟨hE, he⟩
      exact (hM ⟨E, hE, he⟩).elim
  exact ObjectProperty.EssentiallySmall.of_functor P (inclusion X) h_map h_fiber

/-- Representatives retain the original universe bound, for arbitrary schemes and
arbitrary cardinals. This is an existence theorem, not a choice of module sheaves. -/
theorem exists_set_kappaGenerated_representatives (X : Scheme.{u}) (κ : Cardinal.{u}) :
    ∃ (T : Type u) (F : T → X.QCoh),
      (∀ t, (F t).obj.IsKappaGenerated κ) ∧
        ∀ E : X.QCoh, E.obj.IsKappaGenerated κ →
          ∃ t, Nonempty (F t ≅ E) :=
  ObjectProperty.EssentiallySmall.exists_family_representatives
    (fun E : X.QCoh => E.obj.IsKappaGenerated κ)

/-- A single small family covers every term of the finite-type exhaustion on a qcqs
scheme. The directedness and supremum clauses specify its generating property.
The representatives themselves need only be countably generated. -/
theorem exists_small_exhaustive_family (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ (T : Type u) (F : T → X.QCoh),
      (∀ t, (F t).obj.IsKappaGenerated Cardinal.aleph0) ∧
      ∀ E : X.QCoh,
        DirectedOn (· ≤ ·) (Modules.finiteTypeQuasiCoherentSubobjects E.obj) ∧
        IsLUB (Modules.finiteTypeQuasiCoherentSubobjects E.obj)
          (⊤ : Subobject E.obj) ∧
        ∀ G : Subobject E.obj, G ∈ Modules.finiteTypeQuasiCoherentSubobjects E.obj →
          ∃ t, Nonempty ((F t).obj ≅ (G : X.Modules)) := by
  obtain ⟨T, F, hF, hrep⟩ := exists_set_kappaGenerated_representatives X Cardinal.aleph0
  refine ⟨T, F, hF, fun E => ?_⟩
  letI : E.obj.IsQuasicoherent := E.property
  refine ⟨Modules.finiteTypeQuasiCoherentSubobjects_directed E.obj,
    Modules.finiteTypeQuasiCoherentSubobjects_isLUB E.obj, ?_⟩
  intro G hG
  let Y : X.QCoh := ⟨(G : X.Modules), hG.1⟩
  obtain ⟨t, ⟨e⟩⟩ := hrep Y
    ((Modules.finiteTypeQuasiCoherentSubobjects_le_aleph0 E.obj hG).2)
  exact ⟨t, ⟨(inclusion X).mapIso e⟩⟩

/-- Noetherian schemes satisfy the qcqs hypotheses of the exhaustive-family theorem. -/
theorem exists_small_exhaustive_family_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X] :
    ∃ (T : Type u) (F : T → X.QCoh),
      (∀ t, (F t).obj.IsKappaGenerated Cardinal.aleph0) ∧
      ∀ E : X.QCoh,
        DirectedOn (· ≤ ·) (Modules.finiteTypeQuasiCoherentSubobjects E.obj) ∧
        IsLUB (Modules.finiteTypeQuasiCoherentSubobjects E.obj)
          (⊤ : Subobject E.obj) ∧
        ∀ G : Subobject E.obj, G ∈ Modules.finiteTypeQuasiCoherentSubobjects E.obj →
          ∃ t, Nonempty ((F t).obj ≅ (G : X.Modules)) :=
  exists_small_exhaustive_family X

/-- The small exhaustive family separates morphisms: an equalizer containing every
finite-type subobject is the top subobject. -/
theorem exists_small_separating_family (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ (T : Type u) (F : T → X.QCoh),
      (∀ t, (F t).obj.IsKappaGenerated Cardinal.aleph0) ∧
        ObjectProperty.IsSeparating (ObjectProperty.ofObj F) := by
  obtain ⟨T, F, hF, hgen⟩ := exists_small_exhaustive_family X
  refine ⟨T, F, hF, ?_⟩
  intro A B f g hfg
  apply (inclusion X).map_injective
  have hle : (⊤ : Subobject A.obj) ≤ Limits.equalizerSubobject f.hom g.hom := by
    apply (hgen A).2.1.2
    intro G hG
    obtain ⟨t, ⟨e⟩⟩ := (hgen A).2.2 G hG
    have h := congrArg (fun k => (inclusion X).map k)
      (hfg (F t) ⟨t⟩ (ObjectProperty.homMk (e.hom ≫ G.arrow)))
    change (e.hom ≫ G.arrow) ≫ f.hom = (e.hom ≫ G.arrow) ≫ g.hom at h
    have hGfg : G.arrow ≫ f.hom = G.arrow ≫ g.hom :=
      (cancel_epi e.hom).mp (by simpa only [Category.assoc] using h)
    rw [← Subobject.mk_arrow G]
    exact Subobject.mk_le_mk_of_comm (Limits.equalizer.lift G.arrow hGfg)
      (Limits.equalizer.lift_ι G.arrow hGfg)
  have h := Limits.equalizerSubobject_arrow_comp f.hom g.hom
  rw [top_unique hle] at h
  exact (cancel_epi (⊤ : Subobject A.obj).arrow).mp h

/-- In particular, a Noetherian scheme has a generating family indexed in `Type u`. -/
theorem exists_small_separating_family_of_isNoetherian
    (X : Scheme.{u}) [IsNoetherian X] :
    ∃ (T : Type u) (F : T → X.QCoh),
      (∀ t, (F t).obj.IsKappaGenerated Cardinal.aleph0) ∧
        ObjectProperty.IsSeparating (ObjectProperty.ofObj F) :=
  exists_small_separating_family X

end AlgebraicGeometry.Scheme.QCoh
