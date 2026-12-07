module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

/-- A pushout of a short exact complex along its first map remains short exact when
the induced projection to the original cokernel is compatible with the pushout square. -/
theorem shortExact_of_isPushout
    {C : Type u} [Category.{v} C] [Abelian C] {K P K' E M : C}
    (ι : K ⟶ P) (π : P ⟶ M) (hιπ : ι ≫ π = 0)
    (h : (ShortComplex.mk ι π hιπ).ShortExact) (φ : K ⟶ K')
    (j : P ⟶ E) (ι' : K' ⟶ E) (hE : IsPushout ι φ j ι') (π' : E ⟶ M)
    (hj : j ≫ π' = π) (hι'π' : ι' ≫ π' = 0) :
    (ShortComplex.mk ι' π' hι'π').ShortExact := by
  letI := h.mono_f
  letI := h.epi_g
  letI : Mono ι' := Abelian.mono_inr_of_isColimit ι φ hE.isColimit
  letI : Epi π' := epi_of_epi_fac hj
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  apply ShortComplex.exact_of_g_is_cokernel
  refine CokernelCofork.IsColimit.ofπ' π' hι'π' (fun k hk => ?_)
  have hk' : ι ≫ (j ≫ k) = 0 := by
    rw [← Category.assoc, hE.w, Category.assoc, hk, comp_zero]
  refine ⟨h.exact.desc (j ≫ k) hk', ?_⟩
  apply hE.hom_ext
  · simp only [← Category.assoc, hj, h.exact.g_desc]
  · simp only [← Category.assoc, hι'π', zero_comp, hk]

end CategoryTheory.ShortComplex
