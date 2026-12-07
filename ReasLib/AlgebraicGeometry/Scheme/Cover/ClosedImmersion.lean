module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Zariski
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Extension

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty

universe u v

namespace AlgebraicGeometry

/-- A syntomic morphism to a closed immersion is Zariski-locally induced by
syntomic morphisms over the ambient scheme. -/
theorem exists_zariskiCover_of_closedImmersion_syntomic
    {X Y U : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (p : U ⟶ X) [Syntomic p] :
    ∃ (I : Type u) (V : I → Scheme.{u}) (g : ∀ i, V i ⟶ Y),
      (∀ i, Syntomic (g i)) ∧
        ∃ (h : ∀ i, (pullback (g i) f : Scheme.{u}) ⟶ U),
          (∀ i, pullback.snd (g i) f = h i ≫ p) ∧
            Presieve.ofArrows (fun i ↦ (pullback (g i) f : Scheme.{u})) h ∈
              Scheme.zariskiPrecoverage U := sorry

/-- A smooth morphism to a closed immersion is Zariski-locally induced by
smooth morphisms over the ambient scheme. -/
theorem exists_zariskiCover_of_closedImmersion_smooth
    {X Y U : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (p : U ⟶ X) [Smooth p] :
    ∃ (I : Type u) (V : I → Scheme.{u}) (g : ∀ i, V i ⟶ Y),
      (∀ i, Smooth (g i)) ∧
        ∃ (h : ∀ i, (pullback (g i) f : Scheme.{u}) ⟶ U),
          (∀ i, pullback.snd (g i) f = h i ≫ p) ∧
            Presieve.ofArrows (fun i ↦ (pullback (g i) f : Scheme.{u})) h ∈
              Scheme.zariskiPrecoverage U := sorry

set_option backward.isDefEq.respectTransparency false in
/-- An étale morphism to a closed immersion is Zariski-locally induced by
étale morphisms over the ambient scheme. -/
theorem exists_zariskiCover_of_closedImmersion_etale
    {X Y U : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (p : U ⟶ X) [Etale p] :
    ∃ (I : Type u) (V : I → Scheme.{u}) (g : ∀ i, V i ⟶ Y),
      (∀ i, Etale (g i)) ∧
        ∃ (h : ∀ i, (pullback (g i) f : Scheme.{u}) ⟶ U),
          (∀ i, pullback.snd (g i) f = h i ≫ p) ∧
            Presieve.ofArrows (fun i ↦ (pullback (g i) f : Scheme.{u})) h ∈
              Scheme.zariskiPrecoverage U := by
  classical
  let 𝒴 := Y.affineCover
  let 𝒳 : X.OpenCover := 𝒴.pullback₁ f
  let 𝒰 : U.OpenCover := 𝒳.pullback₁ p
  let 𝒲 : U.OpenCover := 𝒰.bind fun j ↦ (𝒰.X j).affineCover
  let q (i : 𝒲.I₀) : 𝒲.X i ⟶ 𝒳.X i.1 :=
    (𝒰.X i.1).affineCover.f i.2 ≫ 𝒳.pullbackHom p i.1
  have hq (i : 𝒲.I₀) : Etale (q i) := by
    dsimp [q, Scheme.Cover.pullbackHom]
    infer_instance
  have hX (j : 𝒴.I₀) : IsAffine (𝒳.X j) := by
    change IsAffine (pullback f (𝒴.f j))
    infer_instance
  have hext (i : 𝒲.I₀) := by
    letI := hX i.1
    letI := hq i
    haveI : IsAffine (𝒲.X i) := by
      change IsAffine ((𝒰.X i.1).affineCover.X i.2)
      dsimp [Scheme.affineCover]
      infer_instance
    haveI : IsClosedImmersion (𝒴.pullbackHom f i.1) := by
      dsimp [Scheme.Cover.pullbackHom]
      infer_instance
    exact Etale.exists_affine_extension_of_closedImmersion
      (𝒴.pullbackHom f i.1) (q i)
  choose V hV g hg he using hext
  let e (i : 𝒲.I₀) := (Over.forget (𝒳.X i.1)).mapIso (he i).some
  let c (i : 𝒲.I₀) : 𝒲.X i ⟶ V i :=
    (e i).hom ≫ pullback.snd (𝒴.pullbackHom f i.1) (g i)
  have H (i : 𝒲.I₀) : IsPullback (q i) (c i)
      (𝒴.pullbackHom f i.1) (g i) := by
    apply (IsPullback.of_hasPullback (𝒴.pullbackHom f i.1) (g i)).of_iso'
      (e i) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact (he i).some.hom.w
    · simp only [Iso.refl_hom, Category.comp_id]
      rfl
    · simp
    · simp
  have H' (i : 𝒲.I₀) : IsPullback (c i) (q i ≫ 𝒳.f i.1)
      (g i ≫ 𝒴.f i.1) f :=
    (H i).flip.paste_vert (IsPullback.of_hasPullback f (𝒴.f i.1)).flip
  have hw (i : 𝒲.I₀) : q i ≫ 𝒳.f i.1 = 𝒲.f i ≫ p := by
    change ((𝒰.X i.1).affineCover.f i.2 ≫ 𝒳.pullbackHom p i.1) ≫
      𝒳.f i.1 = ((𝒰.X i.1).affineCover.f i.2 ≫ 𝒰.f i.1) ≫ p
    rw [Category.assoc, Scheme.Cover.pullbackHom_map, Category.assoc]
  let h (i : 𝒲.I₀) : pullback (g i ≫ 𝒴.f i.1) f ⟶ U :=
    (H' i).isoPullback.inv ≫ 𝒲.f i
  refine ⟨𝒲.I₀, V, (fun i ↦ g i ≫ 𝒴.f i.1), ?_, h, ?_, ?_⟩
  · intro i
    letI := hg i
    infer_instance
  · intro i
    dsimp [h]
    rw [Category.assoc, ← hw]
    exact (H' i).isoPullback_inv_snd.symm
  · apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨i, w, rfl⟩ := 𝒲.exists_eq x
      refine ⟨i, (H' i).isoPullback.hom w, ?_⟩
      change (h i) ((H' i).isoPullback.hom w) = 𝒲.f i w
      rw [← Scheme.Hom.comp_apply]
      simp [h]
    · intro i
      dsimp [h]
      infer_instance

/-- A syntomic cover of a closed subscheme extends to a syntomic cover of the
ambient scheme whose pullback components are empty or factor through the
given cover. -/
theorem exists_cover_factorization_of_closedImmersion_syntomic
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (𝒰 : X.Cover.{v} (precoverage @Syntomic)) :
    ∃ 𝒱 : Y.Cover.{max u v} (precoverage @Syntomic),
      ∀ j : 𝒱.I₀,
        IsEmpty (pullback (𝒱.f j) f : Scheme.{u}) ∨
          ∃ i : 𝒰.I₀, ∃ m : (pullback (𝒱.f j) f : Scheme.{u}) ⟶ 𝒰.X i,
            pullback.snd (𝒱.f j) f = m ≫ 𝒰.f i := sorry

/-- A smooth cover of a closed subscheme extends to a smooth cover of the
ambient scheme whose pullback components are empty or factor through the
given cover. -/
theorem exists_cover_factorization_of_closedImmersion_smooth
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (𝒰 : X.Cover.{v} (precoverage @Smooth)) :
    ∃ 𝒱 : Y.Cover.{max u v} (precoverage @Smooth),
      ∀ j : 𝒱.I₀,
        IsEmpty (pullback (𝒱.f j) f : Scheme.{u}) ∨
          ∃ i : 𝒰.I₀, ∃ m : (pullback (𝒱.f j) f : Scheme.{u}) ⟶ 𝒰.X i,
            pullback.snd (𝒱.f j) f = m ≫ 𝒰.f i := sorry

/-- An étale cover of a closed subscheme extends to an étale cover of the
ambient scheme whose pullback components are empty or factor through the
given cover. -/
theorem exists_cover_factorization_of_closedImmersion_etale
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (𝒰 : X.Cover.{v} (precoverage @Etale)) :
    ∃ 𝒱 : Y.Cover.{max u v} (precoverage @Etale),
      ∀ j : 𝒱.I₀,
        IsEmpty (pullback (𝒱.f j) f : Scheme.{u}) ∨
          ∃ i : 𝒰.I₀, ∃ m : (pullback (𝒱.f j) f : Scheme.{u}) ⟶ 𝒰.X i,
            pullback.snd (𝒱.f j) f = m ≫ 𝒰.f i := sorry

end AlgebraicGeometry
