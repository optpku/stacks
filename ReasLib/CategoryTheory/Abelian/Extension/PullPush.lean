module

public import ReasLib.CategoryTheory.Abelian.Extension.Isomorphism

@[expose] public section

/-!
# Pullbacks and Pushouts of Fixed-Endpoint Extensions

This module gives concrete base-change constructions for short exact sequences with fixed
endpoints.  The constructions retain their chosen pullback and pushout middle objects, while the
quotient-level API records their invariant extension classes.
-/

namespace CategoryTheory

universe v u

open Limits

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C}

namespace Extension

variable {S T : Extension A B}
variable {A' B' : C}

/-- The compatibility needed to define the canonical inclusion into a pullback extension. -/
theorem pullbackInclusion_condition (u : B' ⟶ B) (S : Extension A B) :
    (0 : A ⟶ B') ≫ u = S.f ≫ S.g := by simp [S.zero]

/-- The left map of the pullback extension. -/
noncomputable def pullbackInclusion (u : B' ⟶ B) (S : Extension A B) :
    A ⟶ Limits.pullback u S.g :=
  Limits.pullback.lift 0 S.f (pullbackInclusion_condition u S)

/-- The pullback extension's left map composes trivially with its right map. -/
@[simp] theorem pullbackInclusion_comp_fst (u : B' ⟶ B) (S : Extension A B) :
    pullbackInclusion u S ≫ Limits.pullback.fst u S.g = 0 := by
  change Limits.pullback.lift 0 S.f _ ≫ Limits.pullback.fst u S.g = 0
  rw [Limits.pullback.lift_fst]

/-- The pullback inclusion recovers the original left map through the second projection. -/
@[simp] theorem pullbackInclusion_comp_snd (u : B' ⟶ B) (S : Extension A B) :
    pullbackInclusion u S ≫ Limits.pullback.snd u S.g = S.f := by
  change Limits.pullback.lift 0 S.f _ ≫ Limits.pullback.snd u S.g = S.f
  rw [Limits.pullback.lift_snd]

/-- The short complex defining a pullback extension is short exact. -/
theorem pullbackShortExact (u : B' ⟶ B) (S : Extension A B) :
    (ShortComplex.mk (pullbackInclusion u S) (Limits.pullback.fst u S.g)
      (pullbackInclusion_comp_fst u S)).ShortExact := by
  have hkernel : IsLimit (KernelFork.ofι (pullbackInclusion u S)
      (pullbackInclusion_comp_fst u S)) := by
    refine KernelFork.IsLimit.ofι _ _ (fun {X} k hk =>
      S.shortExact.exact.lift (k ≫ Limits.pullback.snd u S.g) (by
        rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hk,
          zero_comp])) ?_ ?_
    · intro X k hk
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc, pullbackInclusion_comp_fst, comp_zero]
        exact hk.symm
      · rw [Category.assoc, pullbackInclusion_comp_snd]
        exact S.shortExact.exact.lift_f _ _
    · intro X k hk m hm
      apply (cancel_mono S.f).1
      rw [S.shortExact.exact.lift_f]
      simpa only [Category.assoc, pullbackInclusion_comp_snd] using
        congrArg (fun z => z ≫ Limits.pullback.snd u S.g) hm
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ hkernel)
    (mono_of_isLimit_fork hkernel)
    (Abelian.epi_fst_of_isLimit u S.g (Limits.pullback.isLimit _ _))

/-- The compatibility needed to define the canonical projection out of a pushout extension. -/
theorem pushoutProjection_condition (a : A ⟶ A') (S : Extension A B) :
    a ≫ (0 : A' ⟶ B) = S.f ≫ S.g := by simp [S.zero]

/-- The right map of the pushout extension. -/
noncomputable def pushoutProjection (a : A ⟶ A') (S : Extension A B) :
    Limits.pushout a S.f ⟶ B :=
  Limits.pushout.desc (0 : A' ⟶ B) S.g (pushoutProjection_condition a S)

/-- The pushout extension's left map composes trivially with its right map. -/
@[simp] theorem pushoutInl_comp_projection (a : A ⟶ A') (S : Extension A B) :
    Limits.pushout.inl a S.f ≫ pushoutProjection a S = 0 := by
  change Limits.pushout.inl a S.f ≫ Limits.pushout.desc 0 S.g _ = 0
  rw [Limits.pushout.inl_desc]

/-- The pushout projection recovers the original right map through the second inclusion. -/
@[simp] theorem pushoutInr_comp_projection (a : A ⟶ A') (S : Extension A B) :
    Limits.pushout.inr a S.f ≫ pushoutProjection a S = S.g := by
  change Limits.pushout.inr a S.f ≫ Limits.pushout.desc 0 S.g _ = S.g
  rw [Limits.pushout.inr_desc]

/-- The short complex defining a pushout extension is short exact. -/
theorem pushoutShortExact (a : A ⟶ A') (S : Extension A B) :
    (ShortComplex.mk (Limits.pushout.inl a S.f) (pushoutProjection a S)
      (pushoutInl_comp_projection a S)).ShortExact := by
  have hcokernel : IsColimit (CokernelCofork.ofπ (pushoutProjection a S)
      (pushoutInl_comp_projection a S)) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun {X} k hk =>
      S.shortExact.exact.desc (Limits.pushout.inr a S.f ≫ k) (by
        rw [← Category.assoc, ← Limits.pushout.condition, Category.assoc, hk,
          comp_zero])) ?_ ?_
    · intro X k hk
      apply Limits.pushout.hom_ext
      · rw [← Category.assoc, pushoutInl_comp_projection, zero_comp, hk]
      · rw [← Category.assoc, pushoutInr_comp_projection]
        exact S.shortExact.exact.g_desc _ _
    · intro X k hk m hm
      apply (cancel_epi S.g).1
      rw [S.shortExact.exact.g_desc]
      simpa only [← Category.assoc, pushoutInr_comp_projection] using
        congrArg (fun z => Limits.pushout.inr a S.f ≫ z) hm
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ hcokernel)
    (Abelian.mono_inl_of_isColimit a S.f (Limits.pushout.isColimit _ _))
    (epi_of_isColimit_cofork hcokernel)

/-- Pulling back an extension along its right endpoint. -/
@[stacks 010K "fixed-endpoint extension pullback"]
noncomputable def pullback (u : B' ⟶ B) (S : Extension A B) : Extension A B' :=
  Extension.mk
    (Limits.pullback u S.g)
    (pullbackInclusion u S)
    (Limits.pullback.fst u S.g)
    (pullbackInclusion_comp_fst u S)
    (pullbackShortExact u S)

/-- Pushing out an extension along its left endpoint. -/
@[stacks 010K "fixed-endpoint extension pushout"]
noncomputable def pushout (a : A ⟶ A') (S : Extension A B) : Extension A' B :=
  Extension.mk
    (Limits.pushout a S.f)
    (Limits.pushout.inl a S.f)
    (pushoutProjection a S)
    (pushoutInl_comp_projection a S)
    (pushoutShortExact a S)

/-- Isomorphisms of fixed-endpoint extensions are preserved by pullback. -/
theorem isIsomorphic_pullback (u : B' ⟶ B) (h : IsIsomorphic S T) :
    IsIsomorphic (pullback u S) (pullback u T) := by
  obtain ⟨φ⟩ := (Extension.isIsomorphic_iff_nonempty_hom).1 h
  apply (Extension.isIsomorphic_iff_nonempty_hom).2
  let m : Limits.pullback u S.g ⟶ Limits.pullback u T.g :=
    Limits.pullback.lift (Limits.pullback.fst u S.g)
      (Limits.pullback.snd u S.g ≫ φ.hom) (by
        rw [Category.assoc, φ.comm_g]
        exact Limits.pullback.condition)
  have hm_f : (pullback u S).f ≫ m = (pullback u T).f := by
    dsimp [pullback]
    change Extension.pullbackInclusion u S ≫ m = Extension.pullbackInclusion u T
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst,
        Extension.pullbackInclusion_comp_fst, Extension.pullbackInclusion_comp_fst]
    · rw [Category.assoc, Limits.pullback.lift_snd]
      simp only [← Category.assoc, Extension.pullbackInclusion_comp_snd, φ.comm_f,
        Extension.pullbackInclusion_comp_snd]
  have hm_g : m ≫ (pullback u T).g = (pullback u S).g := by
    dsimp [pullback]
    change m ≫ Limits.pullback.fst u T.g = Limits.pullback.fst u S.g
    dsimp [m]
    rw [Limits.pullback.lift_fst]
  exact ⟨{ hom := m, comm_f := hm_f, comm_g := hm_g }⟩

/-- Isomorphisms of fixed-endpoint extensions are preserved by pushout. -/
theorem isIsomorphic_pushout (a : A ⟶ A') (h : IsIsomorphic S T) :
    IsIsomorphic (pushout a S) (pushout a T) := by
  obtain ⟨φ⟩ := (Extension.isIsomorphic_iff_nonempty_hom).1 h
  apply (Extension.isIsomorphic_iff_nonempty_hom).2
  let m : Limits.pushout a S.f ⟶ Limits.pushout a T.f :=
    Limits.pushout.desc (Limits.pushout.inl a T.f)
      (φ.hom ≫ Limits.pushout.inr a T.f) (by
        rw [← Category.assoc, φ.comm_f]
        exact Limits.pushout.condition)
  refine ⟨{ hom := m, comm_f := ?_, comm_g := ?_ }⟩
  · change Limits.pushout.inl a S.f ≫ m = Limits.pushout.inl a T.f
    exact Limits.pushout.inl_desc _ _ _
  · change m ≫ pushoutProjection a T = pushoutProjection a S
    apply Limits.pushout.hom_ext
    · simp only [m, ← Category.assoc, Limits.pushout.inl_desc,
        pushoutInl_comp_projection]
    · simp only [m, ← Category.assoc, Limits.pushout.inr_desc]
      rw [Category.assoc, pushoutInr_comp_projection, φ.comm_g,
        pushoutInr_comp_projection]

end Extension

namespace ExtensionClass

variable {A' A'' B' B'' : C}

/-- Pullback of extension classes along a morphism of right endpoints. -/
@[stacks 010K "extension-class pullback"]
noncomputable def pullback (u : B' ⟶ B) : ExtensionClass A B → ExtensionClass A B' :=
  _root_.Quotient.map (Extension.pullback u) fun _ _ h ↦ Extension.isIsomorphic_pullback u h

/-- Pushout of extension classes along a morphism of left endpoints. -/
@[stacks 010K "extension-class pushout"]
noncomputable def pushout (a : A ⟶ A') : ExtensionClass A B → ExtensionClass A' B :=
  _root_.Quotient.map (Extension.pushout a) fun _ _ h ↦ Extension.isIsomorphic_pushout a h

/-- Pullback on extension classes computes on a representative. -/
theorem pullback_mk (u : B' ⟶ B) (S : Extension A B) :
    pullback u (⟦S⟧ : ExtensionClass A B) = ⟦Extension.pullback u S⟧ := by
  rfl

/-- Pushout on extension classes computes on a representative. -/
theorem pushout_mk (a : A ⟶ A') (S : Extension A B) :
    pushout a (⟦S⟧ : ExtensionClass A B) = ⟦Extension.pushout a S⟧ := by
  rfl

/-- Pullback along the identity of the right endpoint is the identity on extension classes. -/
@[simp, stacks 010L "extension-class pullback identity"]
theorem pullback_id (xi : ExtensionClass A B) :
    pullback (𝟙 B) xi = xi := by
  refine Quotient.inductionOn xi ?_
  intro S
  rw [pullback_mk]
  apply ExtensionClass.mk_eq_mk_of_isIsomorphic
  apply (Extension.isIsomorphic_iff_nonempty_hom).2
  let h : Extension.pullback (𝟙 B) S ⟶ S :=
    { hom := Limits.pullback.snd (𝟙 B) S.g
      comm_f := Extension.pullbackInclusion_comp_snd (𝟙 B) S
      comm_g := by
        change Limits.pullback.snd (𝟙 B) S.g ≫ S.g = Limits.pullback.fst (𝟙 B) S.g
        simpa using (Limits.pullback.condition (f := 𝟙 B) (g := S.g)).symm }
  exact ⟨h⟩

/-- Pushout along the identity of the left endpoint is the identity on extension classes. -/
@[simp, stacks 010L "extension-class pushout identity"]
theorem pushout_id (xi : ExtensionClass A B) :
    pushout (𝟙 A) xi = xi := by
  refine Quotient.inductionOn xi ?_
  intro S
  rw [pushout_mk]
  apply ExtensionClass.mk_eq_mk_of_isIsomorphic
  apply (Extension.isIsomorphic_iff_nonempty_hom).2
  let h : S ⟶ Extension.pushout (𝟙 A) S :=
    { hom := Limits.pushout.inr (𝟙 A) S.f
      comm_f := by
        change S.f ≫ Limits.pushout.inr (𝟙 A) S.f = Limits.pushout.inl (𝟙 A) S.f
        simpa using (Limits.pushout.condition (f := 𝟙 A) (g := S.f)).symm
      comm_g := Extension.pushoutInr_comp_projection (𝟙 A) S }
  letI := Extension.Hom.isIso h
  let h' : Extension.pushout (𝟙 A) S ⟶ S :=
    { hom := inv h.hom
      comm_f := by rw [← h.comm_f]; simp
      comm_g := by rw [← h.comm_g]; simp }
  exact ⟨h'⟩

/-- Pullback along a composite agrees with successive pullbacks on extension classes. -/
theorem pullback_comp (u : B' ⟶ B) (u' : B'' ⟶ B') (xi : ExtensionClass A B) :
    pullback u' (pullback u xi) = pullback (u' ≫ u) xi := by
  refine Quotient.inductionOn xi ?_
  intro S
  rw [pullback_mk, pullback_mk, pullback_mk]
  apply ExtensionClass.mk_eq_mk_of_hom
  let m : Limits.pullback u' (Limits.pullback.fst u S.g) ⟶
      Limits.pullback (u' ≫ u) S.g :=
    Limits.pullback.lift (Limits.pullback.fst _ _)
      (Limits.pullback.snd _ _ ≫ Limits.pullback.snd u S.g) (by
        rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
          Limits.pullback.condition, Category.assoc])
  refine { hom := m, comm_f := ?_, comm_g := ?_ }
  · dsimp [Extension.pullback, Extension.pullbackInclusion, m]
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, Limits.pullback.lift_fst]
    · simp only [Category.assoc, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd_assoc]
  · exact Limits.pullback.lift_fst _ _ _

/-- Pushout along a composite agrees with successive pushouts on extension classes. -/
theorem pushout_comp (a : A ⟶ A') (a' : A' ⟶ A'') (xi : ExtensionClass A B) :
    pushout a' (pushout a xi) = pushout (a ≫ a') xi := by
  refine Quotient.inductionOn xi ?_
  intro S
  rw [pushout_mk, pushout_mk, pushout_mk]
  apply ExtensionClass.mk_eq_mk_of_hom
  let m : Limits.pushout a' (Limits.pushout.inl a S.f) ⟶
      Limits.pushout (a ≫ a') S.f :=
    Limits.pushout.desc (Limits.pushout.inl (a ≫ a') S.f)
      (Limits.pushout.desc (a' ≫ Limits.pushout.inl (a ≫ a') S.f)
        (Limits.pushout.inr (a ≫ a') S.f)
        (by rw [← Category.assoc, Limits.pushout.condition]))
      (by rw [Limits.pushout.inl_desc])
  refine { hom := m, comm_f := ?_, comm_g := ?_ }
  · exact Limits.pushout.inl_desc _ _ _
  · dsimp [Extension.pushout, Extension.pushoutProjection, m]
    apply Limits.pushout.hom_ext
    · simp only [Limits.pushout.inl_desc_assoc, Limits.pushout.inl_desc]
    · simp only [Limits.pushout.inr_desc_assoc, Limits.pushout.inr_desc]
      apply Limits.pushout.hom_ext
      · simp only [Limits.pushout.inl_desc_assoc, Limits.pushout.inl_desc,
          Category.assoc, comp_zero]
      · simp only [Limits.pushout.inr_desc_assoc, Limits.pushout.inr_desc]

/-- Pullback and pushout on independent endpoints commute on extension classes. -/
theorem pullback_pushout (u : B' ⟶ B) (a : A ⟶ A') (xi : ExtensionClass A B) :
    pullback u (pushout a xi) = pushout a (pullback u xi) := by
  refine Quotient.inductionOn xi ?_
  intro S
  rw [pushout_mk, pullback_mk, pullback_mk, pushout_mk]
  symm
  apply ExtensionClass.mk_eq_mk_of_hom
  let j : Limits.pullback u S.g ⟶
      Limits.pullback u (Extension.pushoutProjection a S) :=
    Limits.pullback.lift (Limits.pullback.fst u S.g)
      (Limits.pullback.snd u S.g ≫ Limits.pushout.inr a S.f) (by
        rw [Category.assoc, Extension.pushoutInr_comp_projection]
        exact Limits.pullback.condition)
  let m : Limits.pushout a (Extension.pullbackInclusion u S) ⟶
      Limits.pullback u (Extension.pushoutProjection a S) :=
    Limits.pushout.desc
      (Limits.pullback.lift (0 : A' ⟶ B') (Limits.pushout.inl a S.f)
        (by rw [zero_comp, Extension.pushoutInl_comp_projection])) j (by
      dsimp [j, Extension.pullbackInclusion]
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc, Limits.pullback.lift_fst,
          comp_zero]
      · simp only [Category.assoc, Limits.pullback.lift_snd,
          Limits.pullback.lift_snd_assoc]
        exact Limits.pushout.condition)
  refine { hom := m, comm_f := ?_, comm_g := ?_ }
  · dsimp [Extension.pushout, Extension.pullback, Extension.pullbackInclusion, m]
    exact Limits.pushout.inl_desc _ _ _
  · dsimp [Extension.pushout, Extension.pullback, Extension.pushoutProjection,
      Extension.pullbackInclusion, m, j]
    apply Limits.pushout.hom_ext
    · simp only [Limits.pushout.inl_desc_assoc, Limits.pullback.lift_fst,
        Limits.pushout.inl_desc]
    · simp only [Limits.pushout.inr_desc_assoc, Limits.pullback.lift_fst,
        Limits.pushout.inr_desc]

end ExtensionClass

end

end CategoryTheory
