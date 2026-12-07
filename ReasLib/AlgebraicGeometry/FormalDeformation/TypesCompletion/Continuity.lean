module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion.Adjunction

/-!
# Continuity of completion for limit-preserving functors

Limit-preserving functors on complete local algebras are recovered from the
completion of their restriction to Artinian local algebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

noncomputable section

namespace CompleteLocalAlgCat

private theorem continuity_hom_ext {S T : CompleteLocalAlgCat Λ k}
    {f g : S ⟶ T} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, hf, hf'⟩
  rcases g with ⟨g, hg, hg'⟩
  change f = g at h
  cases h
  rfl

/-- The quotient projections form the maximal-adic truncation cone. -/
def truncationCone (S : CompleteLocalAlgCat Λ k) :
    Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion) where
  pt := S
  π := NatTrans.ofOpSequence (truncationToInclusion S) (fun n ↦ by
    simp only [Functor.const_obj_map, Functor.comp_map,
      truncationSystem, Functor.ofOpSequence_map_homOfLE_succ]
    apply continuity_hom_ext
    apply AlgHom.ext
    intro x
    rfl)

theorem truncationCone_compatible (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) (n : ℕ) :
    (Ideal.Quotient.factorPow (maximalIdeal S) (Nat.add_le_add_right n.le_succ 1)).comp
      (c.π.app (op (n + 1))).toRingHom = (c.π.app (op n)).toRingHom := by
  have h := c.w (homOfLE n.le_succ).op
  simp only [Functor.comp_map, truncationSystem,
    Functor.ofOpSequence_map_homOfLE_succ] at h
  exact congrArg Hom.toRingHom h

/-- Lift a compatible cone of algebra maps using maximal-adic completeness.
The underlying ring map is mathlib's proved complete-ring lift. -/
def truncationConeLiftRingHom (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) :
    c.pt.carrier →+* S.carrier :=
  IsAdicComplete.StrictMono.liftRingHom (maximalIdeal S)
    (fun _ _ h ↦ Nat.add_lt_add_right h 1)
    (fun n ↦ (c.π.app (op n)).toRingHom) (fun {n} ↦ truncationCone_compatible S c n)

set_option backward.isDefEq.respectTransparency false in
/-- Each quotient of the lifted ring map is the corresponding cone component. -/
theorem truncationConeLiftRingHom_apply (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) (n : ℕ)
    (x : c.pt.carrier) :
    Ideal.Quotient.mk (maximalIdeal S ^ (n + 1)) (truncationConeLiftRingHom S c x) =
      (c.π.app (op n)).hom x := by
  unfold truncationConeLiftRingHom
  exact @IsAdicComplete.StrictMono.mk_liftRingHom c.pt.carrier S.carrier
    c.pt.carrier.commRing.toCommSemiring.toNonAssocSemiring S.carrier.commRing
    (maximalIdeal S) (fun n ↦ n + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
    (fun n ↦ (c.π.app (op n)).toRingHom) (fun {n} ↦ truncationCone_compatible S c n)
    inferInstance n x

/-- The complete lift respects the base algebra. -/
def truncationConeLiftAlgHom (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) :
    c.pt.carrier →ₐ[Λ] S.carrier where
  __ := truncationConeLiftRingHom S c
  commutes' a := by
    have h := IsHausdorff.StrictMono.funext' (maximalIdeal S)
      (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      (f := fun a : Λ ↦ truncationConeLiftRingHom S c (algebraMap Λ c.pt.carrier a))
      (g := algebraMap Λ S.carrier) (fun n a ↦ by
        rw [truncationConeLiftRingHom_apply]
        exact (c.π.app (op n)).hom.commutes a)
    exact congrFun h a

theorem truncationConeLift_isLocalHom (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) :
    IsLocalHom (truncationConeLiftAlgHom S c) := by
  have h : (Ideal.Quotient.mk (maximalIdeal S ^ (0 + 1))).comp
      (truncationConeLiftRingHom S c) = (c.π.app (op 0)).toRingHom :=
    RingHom.ext (truncationConeLiftRingHom_apply S c 0)
  haveI : IsLocalHom ((Ideal.Quotient.mk (maximalIdeal S ^ (0 + 1))).comp
      (truncationConeLiftRingHom S c)) := by
    rw [h]
    exact isLocalHom_toRingHom (c.π.app (op 0)).hom
  have hlocal := isLocalHom_of_comp (truncationConeLiftRingHom S c)
    (Ideal.Quotient.mk (maximalIdeal S ^ (0 + 1)))
  exact ⟨fun a ha ↦ hlocal.map_nonunit a ha⟩

theorem truncationConeLift_residue_compat (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) :
    residueCompat (A := c.pt) (B := S) (truncationConeLiftAlgHom S c)
      (truncationConeLift_isLocalHom S c) = residueIsoHom c.pt := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have hp := AlgHom.congr_fun (truncationToInclusion S 0).residue_compat
    (IsLocalRing.residue S.carrier (truncationConeLiftRingHom S c a))
  have hc := AlgHom.congr_fun (c.π.app (op 0)).residue_compat
    (IsLocalRing.residue c.pt.carrier a)
  change (ArtinianLocalAlgCat.inclusion.obj (S.truncation 0)).residueFieldIso
    (IsLocalRing.residue _ (Ideal.Quotient.mk (maximalIdeal S ^ (0 + 1))
      (truncationConeLiftRingHom S c a))) =
    S.residueFieldIso (IsLocalRing.residue S.carrier (truncationConeLiftRingHom S c a)) at hp
  change (ArtinianLocalAlgCat.inclusion.obj (S.truncation 0)).residueFieldIso
    (IsLocalRing.residue _ ((c.π.app (op 0)).hom a)) =
    c.pt.residueFieldIso (IsLocalRing.residue c.pt.carrier a) at hc
  change S.residueFieldIso (IsLocalRing.residue S.carrier
    (truncationConeLiftRingHom S c a)) = c.pt.residueFieldIso (IsLocalRing.residue c.pt.carrier a)
  rw [← hp, ← hc]
  rw [truncationConeLiftRingHom_apply]

/-- The actual lift of a cone of residue-compatible local algebra maps. -/
def truncationConeLift (S : CompleteLocalAlgCat Λ k)
    (c : Cone (S.truncationSystem ⋙ ArtinianLocalAlgCat.inclusion)) : c.pt ⟶ S :=
  Hom.of (truncationConeLiftAlgHom S c) (truncationConeLift_isLocalHom S c)
    (truncationConeLift_residue_compat S c)

/-- A complete local algebra is the limit of its maximal-adic truncations.
The lift is the complete-ring lift, rather than a selection from existence. -/
def truncationConeIsLimit (S : CompleteLocalAlgCat Λ k) : IsLimit (truncationCone S) where
  lift := truncationConeLift S
  fac c j := by
    apply continuity_hom_ext
    apply AlgHom.ext
    intro x
    exact truncationConeLiftRingHom_apply S c j.unop x
  uniq c m hm := by
    apply continuity_hom_ext
    apply AlgHom.ext
    intro x
    have h := IsHausdorff.StrictMono.funext' (maximalIdeal S)
      (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      (f := fun x : c.pt.carrier ↦ m.hom x)
      (g := fun x : c.pt.carrier ↦ (truncationConeLift S c).hom x) (fun n x ↦ by
        change Ideal.Quotient.mk (maximalIdeal S ^ (n + 1)) (m.hom x) =
          Ideal.Quotient.mk (maximalIdeal S ^ (n + 1)) (truncationConeLiftRingHom S c x)
        rw [truncationConeLiftRingHom_apply]
        exact AlgHom.congr_fun (congrArg Hom.hom (hm (op n))) x)
    exact congrFun h x

end CompleteLocalAlgCat

namespace CategoryTheory.Functor

/-- The completion unit at a complete local algebra, with inverse induced by the
explicit truncation limit and preservation of that limit. -/
def typesCompletionUnitIsoApp (G : CompleteLocalAlgCat Λ k ⥤ Type w)
    [PreservesLimits G] (S : CompleteLocalAlgCat Λ k) :
    G.obj S ≅ (typesCompletion (typesRestrictInclusion.obj G)).obj S := by
  letI := preservesSmallestLimits_of_preservesLimits G
  exact (isLimitOfPreserves G (CompleteLocalAlgCat.truncationConeIsLimit S)).conePointUniqueUpToIso
    (limit.isLimit (S.truncationSystem ⋙ typesRestrictInclusion.obj G))

/-- The forward comparison is the quotient-image completion unit. -/
theorem typesCompletionUnitIsoApp_hom (G : CompleteLocalAlgCat Λ k ⥤ Type w)
    [PreservesLimits G] (S : CompleteLocalAlgCat Λ k) :
    (typesCompletionUnitIsoApp G S).hom = (typesCompletionUnit.app G).app S := by
  letI := preservesSmallestLimits_of_preservesLimits G
  apply (limit.isLimit (S.truncationSystem ⋙ typesRestrictInclusion.obj G)).hom_ext
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  exact (ConcreteCategory.congr_hom
    ((isLimitOfPreserves G (CompleteLocalAlgCat.truncationConeIsLimit S)).conePointUniqueUpToIso_hom_comp
      (limit.isLimit (S.truncationSystem ⋙ typesRestrictInclusion.obj G)) j) x).trans
        (typesCompletionUnit_app G S x j.unop).symm

/-- A limit-preserving functor is recovered by the completion of its restriction. -/
instance typesCompletionUnit_isIso (G : CompleteLocalAlgCat Λ k ⥤ Type w)
    [PreservesLimits G] : IsIso (typesCompletionUnit.app G) := by
  haveI (S : CompleteLocalAlgCat Λ k) : IsIso ((typesCompletionUnit.app G).app S) := by
    rw [← typesCompletionUnitIsoApp_hom]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The completion unit is an isomorphism for every representable functor. -/
instance coyoneda_typesCompletionUnit_isIso (R : CompleteLocalAlgCat Λ k) :
    IsIso (typesCompletionUnit.app (coyoneda.obj (op R))) :=
  typesCompletionUnit_isIso (coyoneda.obj (op R))

end CategoryTheory.Functor
