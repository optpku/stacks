module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Algebra.Ring.ULift
public import ReasLib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ind-etale ring homomorphisms

This module owns the categorical presentation of an ind-etale commutative-ring
homomorphism.  The public predicate is phrased for an arbitrary ring map; the
`ULift` bookkeeping required by the categorical owner remains implementation
detail.
-/

open CategoryTheory MorphismProperty RingHom

universe u v w x y

namespace CommRingCat

/-- The morphism property on `CommRingCat` consisting of etale ring maps. -/
abbrev etale : MorphismProperty CommRingCat.{u} :=
  fun _ _ f => f.hom.Etale

/-- Etale morphisms of commutative rings are invariant under isomorphisms. -/
instance etale_respectsIso : CommRingCat.etale.RespectsIso := by
  refine RespectsIso.mk _ ?_ ?_
  · intro R S T e f hf
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective e.commRingCatIsoToRingEquiv.bijective) hf
  · intro R S T e f hf
    exact RingHom.Etale.stableUnderComposition _ _ hf
      (RingHom.Etale.of_bijective e.commRingCatIsoToRingEquiv.bijective)

end CommRingCat

namespace RingHom

private theorem etale_comp_universes
    {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : f.Etale) (hg : g.Etale) :
    (g.comp f).Etale := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra R T := (g.comp f).toAlgebra
  letI : IsScalarTower R S T := .of_algebraMap_eq fun _ => rfl
  letI : Algebra.Etale R S := hf
  letI : Algebra.Etale S T := hg
  exact Algebra.Etale.comp R S T

/-- Étaleness is unchanged by lifting the two carrier universes. -/
theorem Etale.ulift {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    (f : R →+* A) (hf : f.Etale) : f.ulift.{x, y}.Etale := by
  let eR : ULift.{x} R ≃+* R := ULift.ringEquiv
  let eA : ULift.{y} A ≃+* A := ULift.ringEquiv
  change (eA.symm.toRingHom.comp (f.comp eR.toRingHom)).Etale
  exact etale_comp_universes _ _
    (etale_comp_universes _ _
      (RingHom.Etale.of_bijective (f := eR.toRingHom) eR.bijective) hf)
    (RingHom.Etale.of_bijective (f := eA.symm.toRingHom) eA.symm.bijective)

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- The representation-level ind-etale predicate with an arbitrary universe
for the filtered presentation. -/
abbrev IndEtale.Raw (f : R →+* A) : Prop :=
  ind.{w, max u v, max u v + 1} CommRingCat.etale
    (CommRingCat.ofHom f.ulift.{v, u})

/-- A ring map is ind-etale when it is a filtered colimit of etale algebras.
The public owner uses the canonical endpoint universe; arbitrary presentation
sizes belong to `IndEtale.Raw`. -/
@[stacks 097I "ind-etale ring maps"]
abbrev IndEtale (f : R →+* A) : Prop :=
  IndEtale.Raw.{u, v, max u v} f

end

namespace IndEtale

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- An arbitrary-size categorical presentation induces the canonical
ind-etale predicate. -/
theorem ofRaw (f : R →+* A) (h : IndEtale.Raw.{u, v, w} f) :
    f.IndEtale := sorry

/-- An etale ring map is ind-etale. -/
theorem ofEtale (f : R →+* A) (hf : f.Etale) : f.IndEtale := by
  apply MorphismProperty.le_ind CommRingCat.etale
  exact hf.ulift f

/-- A bijective ring map is ind-etale. -/
theorem ofBijective (f : R →+* A) (hf : Function.Bijective f) :
    f.IndEtale := ofEtale f (RingHom.Etale.of_bijective hf)

/-- Precomposing with a base ring equivalence preserves ind-etaleness.
The equivalence has endpoints in the same universe, so the canonical index
universe is unchanged. -/
theorem comp_ringEquiv {R' : Type u} [CommRing R']
    (f : R →+* A) (e : R' ≃+* R) (hf : f.IndEtale) :
    (f.comp e.toRingHom).IndEtale := by
  let e' : ULift.{v} R' ≃+* ULift.{v} R :=
    ULift.ringEquiv.trans (e.trans ULift.ringEquiv.symm)
  exact MorphismProperty.RespectsIso.precomp
    (ind.{max u v, max u v, max u v + 1} CommRingCat.etale)
    e'.toCommRingCatIso.hom (CommRingCat.ofHom f.ulift.{v, u}) hf

end


end IndEtale

namespace IndEtale.Raw

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

section RingEquiv

/-- Precomposition by a ring equivalence preserves an ind-etale presentation.
This is proved directly from the categorical `ind` construction, rather than
using the (more general) composition theorem. -/
theorem comp_ringEquiv {R A T : Type u} [CommRing R] [CommRing A] [CommRing T]
    (e : R ≃+* A) (f : A →+* T)
    (hf : RingHom.IndEtale.Raw.{u, u, u} f) :
    RingHom.IndEtale.Raw.{u, u, u} (f.comp e.toRingHom) := by
  change ind.{u} CommRingCat.etale
    (CommRingCat.ofHom ((f.comp e.toRingHom).ulift.{u, u}))
  let eul : ULift R ≃+* ULift A :=
    (ULift.ringEquiv (R := R)).trans
      (e.trans (ULift.ringEquiv (R := A)).symm)
  have he : IsIso (CommRingCat.ofHom eul.toRingHom) :=
    eul.toCommRingCatIso.isIso_hom
  have h := MorphismProperty.RespectsIso.precomp CommRingCat.etale.ind
    (CommRingCat.ofHom eul.toRingHom) (CommRingCat.ofHom f.ulift.{u, u}) hf
  convert h using 1 <;> ext x <;> rfl

end RingEquiv

/-- An etale ring map has an arbitrary-size ind-etale presentation. -/
theorem ofEtale (f : R →+* A) (hf : f.Etale) : RingHom.IndEtale.Raw f := by
  apply MorphismProperty.le_ind CommRingCat.etale
  exact hf.ulift f

/-- A bijective ring map has an arbitrary-size ind-etale presentation. -/
theorem ofBijective (f : R →+* A) (hf : Function.Bijective f) :
    RingHom.IndEtale.Raw f := ofEtale f (RingHom.Etale.of_bijective hf)

/-- Enlarge the presentation index universe, without changing either carrier. -/
theorem ulift_index (f : R →+* A) (hf : RingHom.IndEtale.Raw.{u, v, w} f) :
    RingHom.IndEtale.Raw.{u, v, max w x} f :=
  MorphismProperty.ind_ulift_index _ hf

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descend a lifted ind-etale presentation without changing its index.
Every stage is small in the original carrier universe because it is of
finite type over the lifted base. The stage models are mathlib's `Shrink`,
with the ring structure and maps transported by `Shrink.ringEquiv`. -/
theorem ind_of_liftFunctor {R A : CommRingCat.{u}} (f : R ⟶ A)
    (hf : ind.{w} CommRingCat.etale
      ((CommRingCat.IndEtaleColimit.liftFunctor.{u, v}).map f)) :
    ind.{w} CommRingCat.etale f := by
  let L := CommRingCat.IndEtaleColimit.liftFunctor.{u, v}
  obtain ⟨J, _, _, D, t, s, hs, hst⟩ := hf
  letI (j : J) : Small.{u} (D.obj j) := by
    letI : Algebra (L.obj R) (D.obj j) := (t.app j).hom.toAlgebra
    letI : Algebra.Etale (L.obj R) (D.obj j) := (hst j).1
    letI : Small.{u} (L.obj R) := small_of_injective
      (f := fun z : ULift.{v} R ↦ z.down) (fun _ _ h ↦ ULift.ext _ _ h)
    exact Algebra.FiniteType.small (R := L.obj R)
  let e (j : J) := Shrink.ringEquiv.{u} (D.obj j)
  let D' : J ⥤ CommRingCat.{u} :=
    { obj j := .of (Shrink.{u} (D.obj j))
      map {i j} a := CommRingCat.ofHom
        ((e j).symm.toRingHom.comp ((D.map a).hom.comp (e i).toRingHom))
      map_id j := by
        ext z
        simp [e]
      map_comp a b := by
        ext z
        simp [e] }
  let t' : (Functor.const J).obj R ⟶ D' :=
    { app j := CommRingCat.ofHom
        ((e j).symm.toRingHom.comp ((t.app j).hom.comp
          ULift.ringEquiv.symm.toRingHom))
      naturality i j a := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        change (e j).symm ((t.app j).hom (ULift.up z)) =
          (e j).symm ((D.map a).hom
            (e i ((e i).symm ((t.app i).hom (ULift.up z)))))
        rw [(e i).apply_symm_apply]
        exact congrArg (fun q ↦ (e j).symm (q.hom (ULift.up z))) (t.naturality a) }
  let s' : D' ⟶ (Functor.const J).obj A :=
    { app j := CommRingCat.ofHom
        (ULift.ringEquiv.toRingHom.comp ((s.app j).hom.comp (e j).toRingHom))
      naturality i j a := by
        ext z
        change ((s.app j).hom (e j ((e j).symm
          ((D.map a).hom (e i z))))).down = ((s.app i).hom (e i z)).down
        rw [(e j).apply_symm_apply]
        exact congrArg (fun q ↦ (q.hom (e i z)).down) (s.naturality a) }
  let α : D' ⋙ L ≅ D := NatIso.ofComponents
    (fun j ↦ (ULift.ringEquiv.trans (e j)).toCommRingCatIso)
    (fun {i j} a ↦ by
      ext z
      change e j ((e j).symm ((D.map a).hom (e i z.down))) =
        (D.map a).hom (e i z.down)
      exact (e j).apply_symm_apply _)
  have hs' : Limits.IsColimit (Limits.Cocone.mk A s') := by
    apply CommRingCat.IndEtaleColimit.ofLiftCoconeIsColimit _
    exact Limits.IsColimit.ofIsoColimit
      ((Limits.IsColimit.precomposeHomEquiv α (Limits.Cocone.mk _ s)).symm hs)
      (Limits.Cocone.ext (Iso.refl _) (fun j ↦ by ext z; rfl))
  refine ⟨J, inferInstance, inferInstance, D', t', s', hs', fun j ↦ ⟨?_, ?_⟩⟩
  · exact etale_comp_universes _ _
      (etale_comp_universes _ _
        (RingHom.Etale.of_bijective ULift.ringEquiv.symm.bijective) (hst j).1)
      (RingHom.Etale.of_bijective (e j).symm.bijective)
  · ext z
    change ((s.app j).hom (e j ((e j).symm
      ((t.app j).hom (ULift.up z))))).down = f.hom z
    rw [(e j).apply_symm_apply]
    exact congrArg (fun q ↦ (q.hom (ULift.up z)).down) (hst j).2

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Remove arbitrary lifts of the endpoint carriers. Only the carriers of
the stages are shrunk; the filtered indexing category is retained. -/
theorem of_ulift (f : R →+* A)
    (hf : RingHom.IndEtale.Raw.{max u x, max v y, w} f.ulift.{x, y}) :
    RingHom.IndEtale.Raw.{u, v, w} f := by
  let L := CommRingCat.IndEtaleColimit.liftFunctor.{max u v, max x y}
  let eR : ULift.{max x y} (ULift.{v} R) ≃+*
      ULift.{max v y} (ULift.{x} R) :=
    ULift.ringEquiv.trans (ULift.ringEquiv.trans
      (ULift.ringEquiv.symm.trans ULift.ringEquiv.symm))
  let eA : ULift.{max x y} (ULift.{u} A) ≃+*
      ULift.{max u x} (ULift.{y} A) :=
    ULift.ringEquiv.trans (ULift.ringEquiv.trans
      (ULift.ringEquiv.symm.trans ULift.ringEquiv.symm))
  have h₁ := MorphismProperty.RespectsIso.precomp
    (ind.{w} CommRingCat.etale) eR.toCommRingCatIso.hom
    (CommRingCat.ofHom (f.ulift.{x, y}).ulift.{max v y, max u x}) hf
  have h₂ := MorphismProperty.RespectsIso.postcomp
    (ind.{w} CommRingCat.etale) eA.toCommRingCatIso.inv
    (eR.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (f.ulift.{x, y}).ulift.{max v y, max u x}) h₁
  have heq : (eR.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (f.ulift.{x, y}).ulift.{max v y, max u x}) ≫
      eA.toCommRingCatIso.inv = L.map (CommRingCat.ofHom f.ulift.{v, u}) := by
    ext z
    rfl
  rw [heq] at h₂
  exact ind_of_liftFunctor _ h₂

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the endpoint carriers under an explicit preservation certificate
for the ring universe embedding. The index universe remains `w`. -/
theorem ulift_of_preserves (f : R →+* A)
    [CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{w, w}
      (CommRingCat.IndEtaleColimit.liftFunctor.{max u v, max x y})]
    (hf : RingHom.IndEtale.Raw.{u, v, w} f) :
    RingHom.IndEtale.Raw.{max u x, max v y, w} f.ulift.{x, y} := by
  let L := CommRingCat.IndEtaleColimit.liftFunctor.{max u v, max x y}
  have hbig : ind.{w} CommRingCat.etale
      (L.map (CommRingCat.ofHom f.ulift.{v, u})) :=
    MorphismProperty.ind_map_of_preserves CommRingCat.etale L
      (fun {_ _} g hg ↦ RingHom.Etale.ulift g.hom hg) _ hf
  let eR : ULift.{max v y} (ULift.{x} R) ≃+*
      ULift.{max x y} (ULift.{v} R) :=
    ULift.ringEquiv.trans (ULift.ringEquiv.trans
      (ULift.ringEquiv.symm.trans ULift.ringEquiv.symm))
  let eA : ULift.{max u x} (ULift.{y} A) ≃+*
      ULift.{max x y} (ULift.{u} A) :=
    ULift.ringEquiv.trans (ULift.ringEquiv.trans
      (ULift.ringEquiv.symm.trans ULift.ringEquiv.symm))
  have h₁ := MorphismProperty.RespectsIso.precomp
    (ind.{w} CommRingCat.etale) eR.toCommRingCatIso.hom
    (L.map (CommRingCat.ofHom f.ulift.{v, u})) hbig
  have h₂ := MorphismProperty.RespectsIso.postcomp
    (ind.{w} CommRingCat.etale) eA.toCommRingCatIso.inv
    (eR.toCommRingCatIso.hom ≫ L.map (CommRingCat.ofHom f.ulift.{v, u})) h₁
  convert h₂ using 1 <;> ext z <;> rfl

end

end IndEtale.Raw

namespace IndEtale.Raw

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The unlifted categorical ind-etale condition on an algebra map is
equivalent to `RingHom.IndEtale.Raw`; this removes representation-specific
`ULift` bookkeeping from downstream statements. -/
theorem algebraMap_iff :
    ind.{v, u, u + 1} CommRingCat.etale (CommRingCat.ofHom (algebraMap R A)) ↔
      RingHom.IndEtale.Raw.{u, u, v} (algebraMap R A) := by
  let eR : CommRingCat.of (ULift.{u} R) ≅ CommRingCat.of R :=
    (ULift.ringEquiv (R := R)).toCommRingCatIso
  let eA : CommRingCat.of (ULift.{u} A) ≅ CommRingCat.of A :=
    (ULift.ringEquiv (R := A)).toCommRingCatIso
  constructor
  · intro h
    change ind.{v, u, u + 1} CommRingCat.etale
      (CommRingCat.ofHom ((algebraMap R A).ulift.{u, u}))
    have h₁ := MorphismProperty.RespectsIso.precomp
      (ind.{v, u, u + 1} CommRingCat.etale) eR.hom
      (CommRingCat.ofHom (algebraMap R A)) h
    have h₂ := MorphismProperty.RespectsIso.postcomp
      (ind.{v, u, u + 1} CommRingCat.etale) eA.symm.hom
      (eR.hom ≫ CommRingCat.ofHom (algebraMap R A)) h₁
    convert h₂ using 1 <;> ext x <;> rfl
  · intro h
    change ind.{v, u, u + 1} CommRingCat.etale
      (CommRingCat.ofHom (algebraMap R A))
    have h₁ := MorphismProperty.RespectsIso.precomp
      (ind.{v, u, u + 1} CommRingCat.etale) eR.inv
      (CommRingCat.ofHom ((algebraMap R A).ulift.{u, u})) h
    have h₂ := MorphismProperty.RespectsIso.postcomp
      (ind.{v, u, u + 1} CommRingCat.etale) eA.hom
      (eR.inv ≫ CommRingCat.ofHom ((algebraMap R A).ulift.{u, u})) h₁
    convert h₂ using 1 <;> ext x <;> rfl

/-- An unlifted categorical ind-etale presentation of an algebra map induces
the arbitrary-size ring-map presentation. -/
theorem of_ind
    (h : ind.{v, u, u + 1} CommRingCat.etale (CommRingCat.ofHom (algebraMap R A))) :
    RingHom.IndEtale.Raw.{u, u, v} (algebraMap R A) :=
  algebraMap_iff.mp h

end

end IndEtale.Raw

end RingHom
