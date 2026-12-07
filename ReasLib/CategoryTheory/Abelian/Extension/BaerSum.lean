module

public import ReasLib.CategoryTheory.Abelian.Extension.PullPush

@[expose] public section

/-!
# Baer Sums of Fixed-Endpoint Extensions

This module constructs the split extension, negation, biproduct extension, and Baer sum before
passing to endpoint-preserving isomorphism classes.  It deliberately keeps the source-facing
quotient operations separate from the canonical additive structure on `Ext B A 1`.
-/

namespace CategoryTheory

universe v u

open Limits

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C}

namespace Extension

variable {S T : Extension A B}

/-- The inclusion and projection of the standard split extension compose to zero. -/
theorem split_zero (A B : C) :
    (biprod.inl : A ⟶ A ⊞ B) ≫ (biprod.snd : A ⊞ B ⟶ B) = 0 := by
  simp

/-- The standard biproduct short complex is short exact. -/
theorem splitShortExact (A B : C) :
    (ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B)
      (split_zero A B)).ShortExact := by
  exact (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact

/-- The standard split extension of `B` by `A`. -/
@[stacks 010L "split fixed-endpoint extension"]
noncomputable def split (A B : C) : Extension A B :=
  Extension.mk
    (A ⊞ B)
    (biprod.inl : A ⟶ A ⊞ B)
    (biprod.snd : A ⊞ B ⟶ B)
    (split_zero A B)
    (splitShortExact A B)

/-- Negating an extension by pushing it out along `-𝟙 A`. -/
@[stacks 010L "negation of a fixed-endpoint extension"]
noncomputable def neg (S : Extension A B) : Extension A B :=
  pushout (-𝟙 A) S

/-- The endpoint maps of the biproduct of two extensions compose to zero. -/
theorem biprodExtension_zero (S T : Extension A B) :
    biprod.map S.f T.f ≫ biprod.map S.g T.g = 0 := by
  apply biprod.hom_ext <;> simp [Category.assoc, S.zero, T.zero]

/-- The short complex obtained by taking the biproduct of two extensions is short exact. -/
theorem biprodExtensionShortExact (S T : Extension A B) :
    (ShortComplex.mk (biprod.map S.f T.f) (biprod.map S.g T.g)
      (biprodExtension_zero S T)).ShortExact := by
  refine { exact := ?_, mono_f := by infer_instance, epi_g := by infer_instance }
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι _ _
    (fun {X} (k : X ⟶ S.E ⊞ T.E) hk => biprod.lift
      (S.shortExact.exact.lift (k ≫ biprod.fst) (by
        simpa [Category.assoc] using congrArg (fun t => t ≫ biprod.fst) hk))
      (T.shortExact.exact.lift (k ≫ biprod.snd) (by
        simpa [Category.assoc] using congrArg (fun t => t ≫ biprod.snd) hk))) ?_ ?_
  · intro X k hk
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      exact S.shortExact.exact.lift_f _ _
    · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
      exact T.shortExact.exact.lift_f _ _
  · intro X k hk m hm
    apply biprod.hom_ext
    · apply (cancel_mono S.f).1
      simpa [Category.assoc, S.shortExact.exact.lift_f] using
        congrArg (fun t => t ≫ biprod.fst) hm
    · apply (cancel_mono T.f).1
      simpa [Category.assoc, T.shortExact.exact.lift_f] using
        congrArg (fun t => t ≫ biprod.snd) hm

/-- The coordinatewise biproduct of two fixed-endpoint extensions. -/
@[stacks 010L "biproduct of fixed-endpoint extensions"]
noncomputable def biprodExtension (S T : Extension A B) : Extension (A ⊞ A) (B ⊞ B) :=
  Extension.mk
    (S.E ⊞ T.E)
    (biprod.map S.f T.f)
    (biprod.map S.g T.g)
    (biprodExtension_zero S T)
    (biprodExtensionShortExact S T)

/-- The Baer sum of two extensions, formed by a biproduct, pullback, and pushout. -/
@[stacks 010L "Baer sum of fixed-endpoint extensions"]
noncomputable def baerSum (S T : Extension A B) : Extension A B :=
  pushout (biprod.desc (𝟙 A) (𝟙 A))
    (pullback (biprod.lift (𝟙 B) (𝟙 B)) (biprodExtension S T))

/-- The short five lemma gives an extension isomorphism from an endpoint-preserving map. -/
private theorem isIsomorphic_of_hom {S T : Extension A B} (φ : S ⟶ T) :
    IsIsomorphic S T := by
  letI : IsIso φ.hom := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
    φ.toShortComplex S.shortExact T.shortExact
    (by change IsIso (𝟙 A); infer_instance) (by change IsIso (𝟙 B); infer_instance)
  refine ⟨{ hom := φ, inv := ?_, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · refine { hom := inv φ.hom, comm_f := ?_, comm_g := ?_ }
    · rw [← φ.comm_f]
      simp
    · rw [← φ.comm_g]
      simp
  · apply Hom.ext
    exact IsIso.hom_inv_id φ.hom
  · apply Hom.ext
    exact IsIso.inv_hom_id φ.hom

/-- Isomorphisms of extensions are preserved by coordinatewise biproducts. -/
theorem isIsomorphic_biprodExtension {S₁ S₂ T₁ T₂ : Extension A B}
    (hS : IsIsomorphic S₁ S₂) (hT : IsIsomorphic T₁ T₂) :
    IsIsomorphic (biprodExtension S₁ T₁) (biprodExtension S₂ T₂) := by
  obtain ⟨eS⟩ := hS
  obtain ⟨eT⟩ := hT
  apply isIsomorphic_of_hom
  refine { hom := biprod.map eS.hom.hom eT.hom.hom, comm_f := ?_, comm_g := ?_ }
  · change biprod.map S₁.f T₁.f ≫ _ = biprod.map S₂.f T₂.f
    apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
        biprod.map_fst_assoc, biprod.map_snd_assoc,
        eS.hom.comm_f, eT.hom.comm_f]
  · change _ ≫ biprod.map S₂.g T₂.g = biprod.map S₁.g T₁.g
    apply biprod.hom_ext <;> simp [Category.assoc, eS.hom.comm_g, eT.hom.comm_g]

/-- Isomorphisms of extensions are preserved by negation. -/
theorem isIsomorphic_neg (h : IsIsomorphic S T) : IsIsomorphic (neg S) (neg T) := by
  obtain ⟨e⟩ := h
  apply isIsomorphic_of_hom
  let m : Limits.pushout (-𝟙 A) S.f ⟶ Limits.pushout (-𝟙 A) T.f :=
    Limits.pushout.desc (Limits.pushout.inl _ _)
      (e.hom.hom ≫ Limits.pushout.inr _ _) (by
        rw [← Category.assoc, e.hom.comm_f]
        exact Limits.pushout.condition)
  refine { hom := m, comm_f := ?_, comm_g := ?_ }
  · exact Limits.pushout.inl_desc _ _ _
  · change m ≫ pushoutProjection (-𝟙 A) T = pushoutProjection (-𝟙 A) S
    apply Limits.pushout.hom_ext
    · simp [m, ← Category.assoc, Limits.pushout.inl_desc]
    · simp only [m, Limits.pushout.inr_desc_assoc]
      rw [Category.assoc, pushoutInr_comp_projection, e.hom.comm_g,
        pushoutInr_comp_projection]

variable {A' B' D D' : C}

/-- A commutative diagram of extensions induces a map between their pullbacks. -/
private theorem exists_pullback_map (S : Extension A B) (T : Extension A' B')
    (a : A ⟶ A') (b : B ⟶ B') (m : S.E ⟶ T.E)
    (hf : S.f ≫ m = a ≫ T.f) (hg : m ≫ T.g = S.g ≫ b)
    (c : D ⟶ B) (c' : D' ⟶ B') (d : D ⟶ D') (hc : c ≫ b = d ≫ c') :
    ∃ n : (pullback c S).E ⟶ (pullback c' T).E,
      (pullback c S).f ≫ n = a ≫ (pullback c' T).f ∧
      n ≫ (pullback c' T).g = (pullback c S).g ≫ d := by
  let n : Limits.pullback c S.g ⟶ Limits.pullback c' T.g :=
    Limits.pullback.lift (Limits.pullback.fst c S.g ≫ d)
      (Limits.pullback.snd c S.g ≫ m) (by
        rw [Category.assoc, ← hc, ← Category.assoc, Limits.pullback.condition,
          Category.assoc, ← hg, ← Category.assoc])
  refine ⟨n, ?_, ?_⟩
  · change pullbackInclusion c S ≫ n = a ≫ pullbackInclusion c' T
    apply Limits.pullback.hom_ext
    · dsimp only [n]
      rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        pullbackInclusion_comp_fst, zero_comp, Category.assoc,
        pullbackInclusion_comp_fst, comp_zero]
    · dsimp only [n]
      rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
        pullbackInclusion_comp_snd, hf, Category.assoc, pullbackInclusion_comp_snd]
  · exact Limits.pullback.lift_fst _ _ _

/-- A commutative diagram of extensions induces a map between their pushouts. -/
private theorem exists_pushout_map (S : Extension A B) (T : Extension A' B')
    (a : A ⟶ A') (b : B ⟶ B') (m : S.E ⟶ T.E)
    (hf : S.f ≫ m = a ≫ T.f) (hg : m ≫ T.g = S.g ≫ b)
    (c : A ⟶ D) (c' : A' ⟶ D') (d : D ⟶ D') (hc : c ≫ d = a ≫ c') :
    ∃ n : (pushout c S).E ⟶ (pushout c' T).E,
      (pushout c S).f ≫ n = d ≫ (pushout c' T).f ∧
      n ≫ (pushout c' T).g = (pushout c S).g ≫ b := by
  let n : Limits.pushout c S.f ⟶ Limits.pushout c' T.f :=
    Limits.pushout.desc (d ≫ Limits.pushout.inl c' T.f)
      (m ≫ Limits.pushout.inr c' T.f) (by
        rw [← Category.assoc, hc, Category.assoc, Limits.pushout.condition,
          ← Category.assoc, ← hf, Category.assoc])
  refine ⟨n, ?_, ?_⟩
  · exact Limits.pushout.inl_desc _ _ _
  · change n ≫ pushoutProjection c' T = pushoutProjection c S ≫ b
    apply Limits.pushout.hom_ext
    · simp only [n, ← Category.assoc, Limits.pushout.inl_desc,
        pushoutInl_comp_projection, zero_comp]
      simp only [Category.assoc, pushoutInl_comp_projection, comp_zero]
    · simp only [n, ← Category.assoc, Limits.pushout.inr_desc]
      rw [Category.assoc, pushoutInr_comp_projection, hg,
        pushoutInr_comp_projection]

/-- Maps of two extensions with common endpoint maps induce a map of Baer sums. -/
private theorem exists_baerSum_map (S T : Extension A B) (S' T' : Extension A' B')
    (a : A ⟶ A') (b : B ⟶ B') (mS : S.E ⟶ S'.E) (mT : T.E ⟶ T'.E)
    (hfS : S.f ≫ mS = a ≫ S'.f) (hgS : mS ≫ S'.g = S.g ≫ b)
    (hfT : T.f ≫ mT = a ≫ T'.f) (hgT : mT ≫ T'.g = T.g ≫ b) :
    ∃ n : (baerSum S T).E ⟶ (baerSum S' T').E,
      (baerSum S T).f ≫ n = a ≫ (baerSum S' T').f ∧
      n ≫ (baerSum S' T').g = (baerSum S T).g ≫ b := by
  have hf : (biprodExtension S T).f ≫ biprod.map mS mT =
      biprod.map a a ≫ (biprodExtension S' T').f := by
    change biprod.map S.f T.f ≫ _ = _ ≫ biprod.map S'.f T'.f
    apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
        biprod.map_fst_assoc, biprod.map_snd_assoc, hfS, hfT]
  have hg : biprod.map mS mT ≫ (biprodExtension S' T').g =
      (biprodExtension S T).g ≫ biprod.map b b := by
    change _ ≫ biprod.map S'.g T'.g = biprod.map S.g T.g ≫ _
    apply biprod.hom_ext <;> simp [Category.assoc, hgS, hgT]
  obtain ⟨n, hnf, hng⟩ := exists_pullback_map
    (biprodExtension S T) (biprodExtension S' T')
    (biprod.map a a) (biprod.map b b) (biprod.map mS mT) hf hg
    (biprod.lift (𝟙 B) (𝟙 B)) (biprod.lift (𝟙 B') (𝟙 B')) b
    (by ext <;> simp [Category.assoc])
  exact exists_pushout_map _ _ (biprod.map a a) b n hnf hng
    (biprod.desc (𝟙 A) (𝟙 A)) (biprod.desc (𝟙 A') (𝟙 A')) a
    (by ext <;> simp)

/-- Isomorphisms of extensions are preserved by Baer sums. -/
theorem isIsomorphic_baerSum {S₁ S₂ T₁ T₂ : Extension A B}
    (hS : IsIsomorphic S₁ S₂) (hT : IsIsomorphic T₁ T₂) :
    IsIsomorphic (baerSum S₁ T₁) (baerSum S₂ T₂) := by
  obtain ⟨eS⟩ := hS
  obtain ⟨eT⟩ := hT
  obtain ⟨m, hf, hg⟩ := exists_baerSum_map S₁ T₁ S₂ T₂ (𝟙 A) (𝟙 B)
    eS.hom.hom eT.hom.hom
    (by simpa using eS.hom.comm_f) (by simpa using eS.hom.comm_g)
    (by simpa using eT.hom.comm_f) (by simpa using eT.hom.comm_g)
  exact isIsomorphic_of_hom
    { hom := m, comm_f := by simpa using hf, comm_g := by simpa using hg }

end Extension

namespace ExtensionClass

variable {A' B' : C}

/-- The class of the standard split extension. -/
@[stacks 010L "zero extension class"]
noncomputable def zero (A B : C) : ExtensionClass A B :=
  ⟦Extension.split A B⟧

/-- Negation on source-facing extension classes. -/
@[stacks 010L "negation of extension classes"]
noncomputable def neg : ExtensionClass A B → ExtensionClass A B :=
  _root_.Quotient.map Extension.neg fun _ _ h ↦ Extension.isIsomorphic_neg h

/-- The Baer sum on source-facing extension classes. -/
@[stacks 010L "Baer sum on extension classes"]
noncomputable def baerSum : ExtensionClass A B → ExtensionClass A B → ExtensionClass A B :=
  _root_.Quotient.map₂ Extension.baerSum fun _ _ h₁ _ _ h₂ ↦
    Extension.isIsomorphic_baerSum h₁ h₂

/-- The chosen zero extension class. -/
noncomputable instance : Zero (ExtensionClass A B) := ⟨zero A B⟩

/-- The chosen negation on extension classes. -/
noncomputable instance : Neg (ExtensionClass A B) := ⟨neg⟩

/-- The chosen Baer-sum addition on extension classes. -/
noncomputable instance : Add (ExtensionClass A B) := ⟨baerSum⟩

/-- Negation computes on a representative extension. -/
theorem neg_mk (S : Extension A B) :
    neg (⟦S⟧ : ExtensionClass A B) = ⟦Extension.neg S⟧ := by
  rfl

/-- The Baer sum computes on representative extensions. -/
theorem baerSum_mk (S T : Extension A B) :
    baerSum (⟦S⟧ : ExtensionClass A B) ⟦T⟧ = ⟦Extension.baerSum S T⟧ := by
  rfl

/-- A map to an extension over a right endpoint identifies its pullback class. -/
private theorem pullback_eq_of_map (u : B' ⟶ B) (S : Extension A B) (T : Extension A B')
    (m : T.E ⟶ S.E) (hf : T.f ≫ m = S.f) (hg : m ≫ S.g = T.g ≫ u) :
    pullback u (⟦S⟧ : ExtensionClass A B) = ⟦T⟧ := by
  symm
  apply Quotient.sound
  apply Extension.isIsomorphic_of_hom
  refine { hom := Limits.pullback.lift T.g m hg.symm, comm_f := ?_, comm_g := ?_ }
  · change T.f ≫ Limits.pullback.lift T.g m _ = Extension.pullbackInclusion u S
    apply Limits.pullback.hom_ext <;>
      simp [Category.assoc, T.zero, hf, Limits.pullback.lift_fst, Limits.pullback.lift_snd]
  · exact Limits.pullback.lift_fst _ _ _

/-- A map from an extension over a left endpoint identifies its pushout class. -/
private theorem pushout_eq_of_map (a : A ⟶ A') (S : Extension A B) (T : Extension A' B)
    (m : S.E ⟶ T.E) (hf : S.f ≫ m = a ≫ T.f) (hg : m ≫ T.g = S.g) :
    pushout a (⟦S⟧ : ExtensionClass A B) = ⟦T⟧ := by
  apply Quotient.sound
  apply Extension.isIsomorphic_of_hom
  refine { hom := Limits.pushout.desc T.f m hf.symm, comm_f := ?_, comm_g := ?_ }
  · exact Limits.pushout.inl_desc _ _ _
  · change Limits.pushout.desc T.f m _ ≫ T.g = Extension.pushoutProjection a S
    apply Limits.pushout.hom_ext <;>
      simp [← Category.assoc, T.zero, hg, Limits.pushout.inl_desc, Limits.pushout.inr_desc]

/-- Pullback preserves Baer sums of extension classes. -/
theorem pullback_baerSum (u : B' ⟶ B) (xi eta : ExtensionClass A B) :
    pullback u (baerSum xi eta) = baerSum (pullback u xi) (pullback u eta) := by
  refine Quotient.inductionOn₂ xi eta ?_
  intro S T
  simp only [baerSum_mk, pullback_mk]
  obtain ⟨m, hf, hg⟩ := Extension.exists_baerSum_map
    (Extension.pullback u S) (Extension.pullback u T) S T (𝟙 A) u
    (Limits.pullback.snd u S.g) (Limits.pullback.snd u T.g)
    (by simpa only [Extension.pullback, Category.id_comp] using
      Extension.pullbackInclusion_comp_snd u S)
    (by simpa only [Extension.pullback] using
      (Limits.pullback.condition (f := u) (g := S.g)).symm)
    (by simpa only [Extension.pullback, Category.id_comp] using
      Extension.pullbackInclusion_comp_snd u T)
    (by simpa only [Extension.pullback] using
      (Limits.pullback.condition (f := u) (g := T.g)).symm)
  exact pullback_eq_of_map u _ _ m (by simpa using hf) hg

/-- Pushout preserves Baer sums of extension classes. -/
theorem pushout_baerSum (a : A ⟶ A') (xi eta : ExtensionClass A B) :
    pushout a (baerSum xi eta) = baerSum (pushout a xi) (pushout a eta) := by
  refine Quotient.inductionOn₂ xi eta ?_
  intro S T
  simp only [baerSum_mk, pushout_mk]
  obtain ⟨m, hf, hg⟩ := Extension.exists_baerSum_map
    S T (Extension.pushout a S) (Extension.pushout a T) a (𝟙 B)
    (Limits.pushout.inr a S.f) (Limits.pushout.inr a T.f)
    (Limits.pushout.condition.symm) (by simpa only [Extension.pushout, Category.comp_id] using
      Extension.pushoutInr_comp_projection a S)
    (Limits.pushout.condition.symm) (by simpa only [Extension.pushout, Category.comp_id] using
      Extension.pushoutInr_comp_projection a T)
  exact pushout_eq_of_map a _ _ m hf (by simpa using hg)

/-- Pullback commutes with negation of extension classes. -/
theorem pullback_neg (u : B' ⟶ B) (xi : ExtensionClass A B) :
    pullback u (neg xi) = neg (pullback u xi) := by
  refine Quotient.inductionOn xi ?_
  intro S
  simp only [neg_mk, pullback_mk]
  obtain ⟨m, hf, hg⟩ := Extension.exists_pushout_map
    (Extension.pullback u S) S (𝟙 A) u (Limits.pullback.snd u S.g)
    (by simpa only [Extension.pullback, Category.id_comp] using
      Extension.pullbackInclusion_comp_snd u S)
    (by simpa only [Extension.pullback] using
      (Limits.pullback.condition (f := u) (g := S.g)).symm)
    (-𝟙 A) (-𝟙 A) (𝟙 A) (by simp)
  exact pullback_eq_of_map u _ _ m (by simpa only [Extension.neg, Category.id_comp] using hf) hg

/-- Pushout commutes with negation of extension classes. -/
theorem pushout_neg (a : A ⟶ A') (xi : ExtensionClass A B) :
    pushout a (neg xi) = neg (pushout a xi) := by
  refine Quotient.inductionOn xi ?_
  intro S
  simp only [neg_mk, pushout_mk]
  obtain ⟨m, hf, hg⟩ := Extension.exists_pushout_map
    S (Extension.pushout a S) a (𝟙 B) (Limits.pushout.inr a S.f)
    (Limits.pushout.condition.symm) (by simpa only [Extension.pushout, Category.comp_id] using
      Extension.pushoutInr_comp_projection a S)
    (-𝟙 A) (-𝟙 A') a (by simp)
  exact pushout_eq_of_map a _ _ m hf (by simpa only [Extension.neg, Category.comp_id] using hg)

end ExtensionClass

end

end CategoryTheory
