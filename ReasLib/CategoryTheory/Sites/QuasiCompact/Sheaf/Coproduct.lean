module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf

/-!
# Finite coproducts of quasi-compact sheaves

This file owns the coproduct-local-surjectivity and finite-coproduct closure
API for quasi-compact set-valued sheaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe u v

namespace CategoryTheory.Sheaf.LocalSurjectivity

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A pullback of a locally surjective map of set-valued sheaves is locally surjective. -/
theorem pullback_snd
    {F G H : Sheaf J (Type (max u v))} (f : F ⟶ H) (g : G ⟶ H)
    [HasPullback f g] (hf : IsLocallySurjective f) :
    IsLocallySurjective (Limits.pullback.snd f g) := by
  letI := hf
  constructor
  intro U s
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J f.hom (g.hom.app _ s))
  intro V φ hφ
  obtain ⟨t, ht⟩ := hφ
  have ht' : f.hom.app (op V) t = g.hom.app (op V) (G.obj.map φ.op s) :=
    ht.trans (g.hom.naturality_apply φ.op s).symm
  let E := sheafToPresheaf J (Type (max u v)) ⋙
    (evaluation Cᵒᵖ (Type (max u v))).obj (op V)
  have hc := (IsPullback.of_hasPullback f g).map E
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback hc t (G.obj.map φ.op s) ht'
  exact ⟨z, hz⟩

/-- A finite coproduct of componentwise locally surjective maps of sheaves is locally
surjective. -/
theorem sigmaDesc_of_componentwise
    {α : Type*} [Finite α]
    (Y F : α → Sheaf J (Type (max u v))) [HasCoproduct Y] [HasCoproduct F]
    (γ : ∀ a, Y a ⟶ F a)
    (hγ : ∀ a, IsLocallySurjective (γ a)) :
    IsLocallySurjective (Limits.Sigma.desc fun a ↦ γ a ≫ Limits.Sigma.ι F a) := by
  letI : ∀ a, Epi (γ a) := fun a ↦ (Sheaf.isLocallySurjective_iff_epi (γ a)).1 (hγ a)
  exact (Sheaf.isLocallySurjective_iff_epi (Limits.Sigma.map γ)).2 inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct local-surjectivity comparison for an index type small relative to the
ambient sheaf universe. -/
theorem sigmaDesc_iff_presheaf_of_small.{wι}
    {ι : Type wι} [Small.{max u v} ι] (X : ι → Sheaf J (Type (max u v)))
    {G : Sheaf J (Type (max u v))}
    (α : ∀ i, X i ⟶ G) [HasCoproduct X]
    [HasCoproduct fun i ↦ (X i).obj] :
    IsLocallySurjective (Limits.Sigma.desc α) ↔
      Presheaf.IsLocallySurjective J (Limits.Sigma.desc fun i ↦ (α i).hom) := by
  let Q := ∐ fun i ↦ (X i).obj
  let a := Discrete.compNatIsoDiscrete X (sheafToPresheaf J (Type (max u v)))
  let c : Cocone (Discrete.functor X ⋙ sheafToPresheaf J (Type (max u v))) :=
    (Cocone.precompose a.hom).obj
      (Cofan.mk Q (fun i ↦ Sigma.ι (fun i ↦ (X i).obj) i))
  let hc : IsColimit c := (IsColimit.precomposeHomEquiv a _).symm
    (coproductIsCoproduct (fun i ↦ (X i).obj))
  let d := Sheaf.sheafifyCocone c
  let hd : IsColimit d := Sheaf.isColimitSheafifyCocone c hc
  let e := hd.coconePointUniqueUpToIso (coproductIsCoproduct X)
  let f : Q ⟶ G.obj := Sigma.desc fun i ↦ (α i).hom
  let g : (presheafToSheaf J (Type (max u v))).obj Q ⟶ G :=
    ((sheafificationAdjunction J (Type (max u v))).homEquiv Q G).symm f
  have fac : toSheafify J Q ≫ g.hom = f := by
    exact toSheafify_sheafifyLift J f G.property
  have he : e.hom ≫ Sigma.desc α = g := by
    apply hd.hom_ext
    rintro ⟨i⟩
    have hi : d.ι.app ⟨i⟩ ≫ g = α i := by
      apply Sheaf.hom_ext
      change (d.ι.app ⟨i⟩).hom ≫ g.hom = (α i).hom
      rw [Sheaf.sheafifyCocone_ι_app_val]
      change (Sigma.ι (fun i ↦ (X i).obj) i ≫ toSheafify J Q) ≫ g.hom = _
      rw [Category.assoc, fac]
      exact Sigma.ι_desc (fun i ↦ (α i).hom) i
    rw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact (Sigma.ι_desc α i).trans hi.symm
  change Presheaf.IsLocallySurjective J (Sigma.desc α).hom ↔ _
  calc
    Presheaf.IsLocallySurjective J (Sigma.desc α).hom ↔
        Presheaf.IsLocallySurjective J g.hom := by
      rw [← he]
      exact (Presheaf.comp_isLocallySurjective_iff J e.hom.hom (Sigma.desc α).hom).symm
    _ ↔ Presheaf.IsLocallySurjective J (toSheafify J Q ≫ g.hom) :=
      (Presheaf.comp_isLocallySurjective_iff J (toSheafify J Q) g.hom).symm
    _ ↔ Presheaf.IsLocallySurjective J f := by rw [fac]

/-- Local surjectivity of a coproduct map of sheaves is equivalent to local surjectivity
of its underlying presheaf coproduct map. -/
theorem sigmaDesc_iff_presheaf
    {ι : Type (max u v)} (X : ι → Sheaf J (Type (max u v)))
    {G : Sheaf J (Type (max u v))}
    (α : ∀ i, X i ⟶ G) [HasCoproduct X] :
    IsLocallySurjective (Limits.Sigma.desc α) ↔
      Presheaf.IsLocallySurjective J (Limits.Sigma.desc fun i ↦ (α i).hom) :=
  sigmaDesc_iff_presheaf_of_small X α

/-- Pulling back every summand of a locally surjective coproduct map preserves local
surjectivity of the resulting coproduct map. -/
theorem sigmaDesc_pullbackSnd
    {F G : Sheaf J (Type (max u v))} (q : F ⟶ G)
    {ι : Type (max u v)} (X : ι → Sheaf J (Type (max u v)))
    (α : ∀ i, X i ⟶ G)
    [HasCoproduct X] [HasCoproduct fun i ↦ pullback (α i) q]
    (hα : IsLocallySurjective (Limits.Sigma.desc α)) :
    IsLocallySurjective (Limits.Sigma.desc fun i ↦ pullback.snd (α i) q) := by
  let p := Sigma.desc fun i ↦ (α i).hom
  letI : Presheaf.IsLocallySurjective J p :=
    (Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf X α).1 hα
  rw [Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf]
  refine ⟨fun {U} s ↦ J.superset_covering ?_ (Presheaf.imageSieve_mem J p (q.hom.app (op U) s))⟩
  intro V f hf
  obtain ⟨t, ht⟩ := hf
  let E := (evaluation Cᵒᵖ (Type (max u v))).obj (op V)
  have hc := isColimitOfHasCoproductOfPreservesColimit E (fun i ↦ (X i).obj)
  obtain ⟨i, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit hc t
  change (Sigma.ι (fun i ↦ (X i).obj) i).app (op V) x = t at hx
  have hxx : (α i).hom.app (op V) x =
      q.hom.app (op V) (F.obj.map f.op s) := by
    have hfac := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Sigma.ι_desc (fun i ↦ (α i).hom) i) (op V)) x
    change _ = q.hom.app (op V) (F.obj.map f.op s)
    change ((Sigma.ι (fun i ↦ (X i).obj) i ≫ p).app (op V)) x = _ at hfac
    rw [NatTrans.comp_app, types_comp_apply] at hfac
    rw [← hfac, hx, ht]
    exact (q.hom.naturality_apply f.op s).symm
  have hp := (IsPullback.of_hasPullback (α i) q).map
    (sheafToPresheaf J (Type (max u v)) ⋙ E)
  obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback hp x (F.obj.map f.op s) hxx
  refine ⟨(Sigma.ι (fun i ↦ (pullback (α i) q).obj) i).app (op V) z, ?_⟩
  have hfac := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_desc
      (fun i ↦ (pullback.snd (α i) q).hom) i) (op V)) z
  rw [NatTrans.comp_app, types_comp_apply] at hfac
  exact hfac.trans hz₂


end CategoryTheory.Sheaf.LocalSurjectivity

namespace CategoryTheory.Sheaf.IsQuasiCompactObject

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} [HasWeakSheafify J (Type (max u v))]

/-- Quasi-compact sheaf objects are stable under isomorphism. -/
instance isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms
      (IsQuasiCompactObject : ObjectProperty (Sheaf J (Type (max u v)))) where
  of_iso {F G} e hF := by
    constructor
    intro ι X _ π hπ
    letI : IsLocallySurjective π := hπ
    obtain ⟨T, hT, hπT⟩ := hF.finiteSubcoproduct X (π ≫ e.inv) inferInstance
    have he : Sigma.descReindex X (π ≫ e.inv) (Subtype.val : T → ι) ≫ e.hom =
        Sigma.descReindex X π (Subtype.val : T → ι) := by
      simp only [Sigma.descReindex, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    letI : IsLocallySurjective
        (Sigma.descReindex X (π ≫ e.inv) (Subtype.val : T → ι)) := hπT
    refine ⟨T, hT, ?_⟩
    rw [← he]
    infer_instance

/-- A finite coproduct of quasi-compact sheaves is quasi-compact. -/
theorem finiteCoproduct
    {α : Type*} [Finite α] (F : α → Sheaf J (Type (max u v))) [HasCoproduct F]
    (hF : ∀ a, IsQuasiCompactObject (F a)) :
    IsQuasiCompactObject (∐ F) := by
  classical
  constructor
  intro ι X _ π hπ
  let a : ∀ i, X i ⟶ ∐ F := fun i ↦ Sigma.ι X i ≫ π
  have ha : IsLocallySurjective (Sigma.desc a) := by
    have he : Sigma.desc a = π := by
      apply Sigma.hom_ext
      intro i
      exact Sigma.ι_desc a i
    rwa [he]
  let P := fun j i ↦ pullback (a i) (Sigma.ι F j)
  let b := fun j i ↦ pullback.snd (a i) (Sigma.ι F j)
  have hb (j : α) : IsLocallySurjective (Sigma.desc (b j)) :=
    LocalSurjectivity.sigmaDesc_pullbackSnd (Sigma.ι F j) X a ha
  have hfinite (j : α) := (hF j).finiteSubcoproduct (P j) (Sigma.desc (b j)) (hb j)
  choose T hT hbT using hfinite
  let Q : Set ι := ⋃ j, T j
  have hQ : Q.Finite := Set.finite_iUnion hT
  let πQ := Sigma.descReindex X π (Subtype.val : Q → ι)
  have hfac (j : α) :
      ∃ q : (∐ fun i : T j ↦ P j i.val) ⟶ ∐ fun i : Q ↦ X i.val,
        q ≫ πQ =
          Sigma.descReindex (P j) (Sigma.desc (b j)) (Subtype.val : T j → ι) ≫
            Sigma.ι F j := by
    refine ⟨Sigma.desc fun i ↦ pullback.fst (a i.val) (Sigma.ι F j) ≫
      Sigma.ι (fun i : Q ↦ X i.val)
        ⟨i.val, Set.mem_iUnion.mpr ⟨j, i.property⟩⟩, ?_⟩
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc_assoc, Category.assoc, πQ, Sigma.descReindex,
      Sigma.ι_comp_map'_assoc, Category.id_comp]
    exact pullback.condition
  letI : Epi πQ := ⟨fun {Z} f g hfg ↦ by
    apply Sigma.hom_ext
    intro j
    letI : IsLocallySurjective
        (Sigma.descReindex (P j) (Sigma.desc (b j)) (Subtype.val : T j → ι)) := hbT j
    apply (cancel_epi
      (Sigma.descReindex (P j) (Sigma.desc (b j)) (Subtype.val : T j → ι))).1
    obtain ⟨q, hq⟩ := hfac j
    calc
      _ = q ≫ (πQ ≫ f) := by
        simpa only [Category.assoc] using (congrArg (· ≫ f) hq).symm
      _ = q ≫ (πQ ≫ g) := congrArg (q ≫ ·) hfg
      _ = _ := by
        simpa only [Category.assoc] using congrArg (· ≫ g) hq⟩
  exact ⟨Q, hQ, (Sheaf.isLocallySurjective_iff_epi _).2 inferInstance⟩

/-- Lemma 7.17.6 (0GMQ): quasi-compact sheaf objects are closed under finite coproducts. -/
@[stacks 0GMQ]
instance isClosedUnderFiniteCoproducts :
    ObjectProperty.IsClosedUnderFiniteCoproducts
      (IsQuasiCompactObject : ObjectProperty (Sheaf J (Type (max u v)))) where
  isClosedUnderColimitsOfShape α _ :=
    ObjectProperty.IsClosedUnderColimitsOfShape.mk' (by
      rintro _ ⟨F, hF⟩
      exact ObjectProperty.prop_of_iso _
        (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))).symm
        (finiteCoproduct (fun a ↦ F.obj ⟨a⟩) (fun a ↦ hF ⟨a⟩)))

end CategoryTheory.Sheaf.IsQuasiCompactObject
