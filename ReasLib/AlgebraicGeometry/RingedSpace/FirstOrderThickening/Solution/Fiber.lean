module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Functoriality
import all ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Functoriality
import all ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.IsoClass

/-!
# The Ext¹ fibre classifying first-order ringed-space solutions

Solution classes are canonically equivalent to the fibre of derived restriction over the
coefficient image of the tautological extension class.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Solution
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Solution

variable {S S' X : RingedSpace.{u}}
variable (t : S ⟶ S') [IsFirstOrderThickening t]
variable (f : X ⟶ S) (G : X.Modules)
variable (c : Hom.idealModule t ⟶ (f _*).obj G)

/-- The kernel module of an identity morphism is zero. -/
private theorem identityIdealModule_isZero (T : RingedSpace.{u}) :
    Limits.IsZero (Hom.idealModule (𝟙 T)) := by
  have h : Limits.IsZero (Hom.kernelIdealSheaf (𝟙 T)) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    ext U x
    apply SheafOfModules.RingedSite.KernelIdeal.ιApp_injective
      (Hom.commRingSheafPushforwardMap (𝟙 T)) U
    have hx := SheafOfModules.RingedSite.KernelIdeal.ιApp_mem_sectionIdeal
      (Hom.commRingSheafPushforwardMap (𝟙 T)) U x
    change SheafOfModules.RingedSite.KernelIdeal.ιApp
      (Hom.commRingSheafPushforwardMap (𝟙 T)) U x = 0 at hx
    change SheafOfModules.RingedSite.KernelIdeal.ιApp
      (Hom.commRingSheafPushforwardMap (𝟙 T)) U x =
        SheafOfModules.RingedSite.KernelIdeal.ιApp
          (Hom.commRingSheafPushforwardMap (𝟙 T)) U 0
    exact hx.trans (map_zero ((Hom.kernelIdealι (𝟙 T)).val.app U).hom).symm
  exact h.of_iso ((pullbackIdIso T).app (Hom.kernelIdealSheaf (𝟙 T)))

/-- The tautological identity-base diagram induces the zero kernel map. -/
private theorem selfSolution_induces :
    kernelMapOf (𝟙 S') t t inferInstance (𝟙 S') rfl ≫
      (t _*).map (Iso.refl (Hom.idealModule t)).hom =
        zeroKernelMap t (Hom.idealModule t) := by
  exact (identityIdealModule_isZero S').eq_of_src _ _

/-- The tautological solution of the identity diagram, with middle space `S'`. -/
def selfSolution : Solution (𝟙 S') t (Hom.idealModule t) (zeroKernelMap t (Hom.idealModule t)) :=
  Solution.of (𝟙 S') t (Hom.idealModule t) (zeroKernelMap t (Hom.idealModule t))
    t (𝟙 S') rfl (Iso.refl _) (by exact selfSolution_induces t)

/-- The carrier of the tautological solution is `S'`. -/
theorem selfSolution_space : (selfSolution t).space = S' := rfl

/-- The thickening of the tautological solution is `t`. -/
theorem selfSolution_i : (selfSolution t).i = t := rfl

/-- The structure map of the tautological solution is the identity on `S'`. -/
theorem selfSolution_f' : (selfSolution t).f' = 𝟙 S' := rfl

/-- The Ext¹ class of the tautological extension of `𝒪_S` by the kernel of `t`. -/
def selfExtensionClass :
    Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := S.Modules)).obj NL[t],
      (DerivedCategory.Q (C := S.Modules)).obj
        ((CochainComplex.singleFunctor S.Modules 0).obj (Hom.idealModule t))) :=
  (extensionEquiv t (Hom.idealModule t)).symm (isoClassMk (selfSolution t))

/-- The tautological class is the inverse extension-classification image of its solution. -/
theorem selfExtensionClass_spec :
    selfExtensionClass t =
      (extensionEquiv t (Hom.idealModule t)).symm (isoClassMk (selfSolution t)) := rfl

/-- A solution's square also commutes after forgetting to the identity base. -/
private theorem toIdentitySolution_commutes (sol : Solution t f G c) :
    sol.i ≫ sol.f' = (f ≫ t) ≫ 𝟙 S' := by simpa using sol.commutes

/-- Forgetting to the identity base induces the zero kernel map. -/
private theorem toIdentitySolution_induces (sol : Solution t f G c) :
    kernelMapOf (𝟙 S') (f ≫ t) sol.i sol.i_isFirstOrder sol.f'
        (toIdentitySolution_commutes t f G c sol) ≫
      ((f ≫ t) _*).map sol.kernelIso.hom = zeroKernelMap (f ≫ t) G := by
  exact (identityIdealModule_isZero S').eq_of_src _ _

/-- Forget a deformation solution to its relative square-zero algebra extension. -/
def toIdentitySolution (sol : Solution t f G c) :
    Solution (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G) where
  space := sol.space
  i := sol.i
  i_isFirstOrder := sol.i_isFirstOrder
  f' := sol.f'
  commutes := by exact toIdentitySolution_commutes t f G c sol
  kernelIso := sol.kernelIso
  induces_c := by exact toIdentitySolution_induces t f G c sol

/-- Forgetting to the identity diagram preserves the middle ringed space. -/
theorem toIdentitySolution_space (sol : Solution t f G c) :
    (toIdentitySolution t f G c sol).space = sol.space := rfl

/-- Forgetting to the identity diagram preserves the thickening of `X`. -/
theorem toIdentitySolution_i (sol : Solution t f G c) :
    (toIdentitySolution t f G c sol).i = sol.i := rfl

/-- Forgetting to the identity diagram preserves the structure map to `S'`. -/
theorem toIdentitySolution_f' (sol : Solution t f G c) :
    (toIdentitySolution t f G c sol).f' = sol.f' := rfl

/-- Isomorphic solutions have the same class of their underlying algebra extensions. -/
private theorem toExtClass_respectsIso (first second : Solution t f G c)
    (h : (isoSetoid t f G c).r first second) :
    (extensionEquiv (f ≫ t) G).symm (isoClassMk (toIdentitySolution t f G c first)) =
      (extensionEquiv (f ≫ t) G).symm
        (isoClassMk (toIdentitySolution t f G c second)) := by
  apply congrArg (extensionEquiv (f ≫ t) G).symm
  apply Quotient.sound
  unfold isoSetoid at h ⊢
  rcases h with ⟨φ⟩
  letI := first.i_isFirstOrder
  letI := second.i_isFirstOrder
  letI := (toIdentitySolution t f G c first).i_isFirstOrder
  letI := (toIdentitySolution t f G c second).i_isFirstOrder
  exact ⟨{ hom := φ.hom
           comm_top := φ.comm_top
           comm_right := φ.comm_right
           induces := by
             have hφ := φ.induces
             unfold Solution.compare at hφ ⊢
             exact hφ }⟩

/-- The Ext¹ class of the relative algebra extension underlying a solution class. -/
def toExtClass (p : IsoClass t f G c) :
    Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := X.Modules)).obj NL[f ≫ t],
      (DerivedCategory.Q (C := X.Modules)).obj ((CochainComplex.singleFunctor X.Modules 0).obj G)) :=
  Quotient.liftOn p
    (fun sol ↦
      (extensionEquiv (f ≫ t) G).symm (isoClassMk (toIdentitySolution t f G c sol)))
    (by exact toExtClass_respectsIso t f G c)

/-- The Ext¹ class on a representative is the inverse extension-classification image. -/
theorem toExtClass_mk (sol : Solution t f G c) :
    toExtClass t f G c (isoClassMk sol) =
      (extensionEquiv (f ≫ t) G).symm (isoClassMk (toIdentitySolution t f G c sol)) := rfl

/-- The fibre of derived restriction over the coefficient image of the tautological class. -/
abbrev solutionExtFiber :=
  {ζ :
      Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := X.Modules)).obj NL[f ≫ t],
        (DerivedCategory.Q (C := X.Modules)).obj ((CochainComplex.singleFunctor X.Modules 0).obj G)) //
    extOne_comap t f ζ = extOne_map (cPull t f c) (selfExtensionClass t)}

/-- A fibre element restricts to the coefficient image of the tautological class. -/
theorem mem_solutionExtFiber (ζ : solutionExtFiber t f G c) :
    extOne_comap t f ζ.val = extOne_map (cPull t f c) (selfExtensionClass t) := ζ.property

/-- An identity-base extension commutes with the original base thickening. -/
private theorem ofFiber_commutes
    (SB : Solution (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G)) :
    SB.i ≫ SB.f' = f ≫ t := by simpa using SB.commutes

/-- An extension with the prescribed restricted class induces the prescribed kernel map. -/
private theorem ofFiber_induces
    (SB : Solution (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G))
    (h : extOne_comap t f ((extensionEquiv (f ≫ t) G).symm (isoClassMk SB)) =
      extOne_map (cPull t f c) (selfExtensionClass t)) :
    kernelMapOf t f SB.i SB.i_isFirstOrder SB.f' (ofFiber_commutes t f G SB) ≫
      (f _*).map SB.kernelIso.hom = c := by
  letI := SB.i_isFirstOrder
  letI := (selfSolution t).i_isFirstOrder
  have hc : (pullbackPushforwardAdjunction f).homEquiv _ _ (cPull t f c) = c := by
    rw [cPull, ← Adjunction.homEquiv_counit]
    exact Equiv.apply_symm_apply _ c
  obtain ⟨φ⟩ := (fittingMap_nonempty_iff (cPull t f c) (selfSolution t) SB).mpr h.symm
  rcases φ with ⟨hom, htop, hright, hi⟩
  have hhom : hom = SB.f' := by
    simpa [selfSolution, Solution.of] using hright
  subst hom
  unfold RelativeDiagram.ofIdentityBase at hi
  dsimp only [selfSolution, Solution.of] at hi
  change kernelMapOf t f SB.i SB.i_isFirstOrder SB.f' htop =
    (Iso.refl (Hom.idealModule t)).hom ≫
      (pullbackPushforwardAdjunction f).homEquiv _ _ (cPull t f c) ≫
      (f _*).map SB.kernelIso.inv at hi
  rw [hc, Iso.refl_hom, Category.id_comp] at hi
  have hi' := congrArg
    (fun k : Hom.idealModule t ⟶ (f _*).obj (Hom.idealModule SB.i) ↦
      k ≫ (f _*).map SB.kernelIso.hom) hi
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id] at hi'
  exact hi'.trans
    ((congrArg (fun k ↦ c ≫ k) ((f _*).map_id G)).trans (Category.comp_id c))

/-- Reinterpret an identity-base extension with the prescribed restricted class as a solution. -/
def ofCompatibleIdentitySolution
    (SB : Solution (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G))
    (h : extOne_comap t f ((extensionEquiv (f ≫ t) G).symm (isoClassMk SB)) =
      extOne_map (cPull t f c) (selfExtensionClass t)) : Solution t f G c where
  space := SB.space
  i := SB.i
  i_isFirstOrder := SB.i_isFirstOrder
  f' := SB.f'
  commutes := by exact ofFiber_commutes t f G SB
  kernelIso := SB.kernelIso
  induces_c := by exact ofFiber_induces t f G c SB h

/-- Compatible reconstruction as a function of its certificate respects extension isomorphism. -/
private theorem ofCompatibleIdentitySolution_congr
    (first second : Solution (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G))
    (h : (isoSetoid (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G)).r first second) :
    HEq (fun hCompatibility ↦
      isoClassMk (ofCompatibleIdentitySolution t f G c first hCompatibility))
      (fun hCompatibility ↦
        isoClassMk (ofCompatibleIdentitySolution t f G c second hCompatibility)) := by
  have heq : isoClassMk first = isoClassMk second := Quotient.sound h
  apply Function.hfunext (congrArg (fun q ↦
    extOne_comap t f ((extensionEquiv (f ≫ t) G).symm q) =
      extOne_map (cPull t f c) (selfExtensionClass t)) heq)
  intro hfirst hsecond _
  apply heq_of_eq
  apply Quotient.sound
  unfold isoSetoid at h ⊢
  rcases h with ⟨φ⟩
  letI := first.i_isFirstOrder
  letI := second.i_isFirstOrder
  letI := (ofCompatibleIdentitySolution t f G c first hfirst).i_isFirstOrder
  letI := (ofCompatibleIdentitySolution t f G c second hsecond).i_isFirstOrder
  exact ⟨{ hom := φ.hom
           comm_top := φ.comm_top
           comm_right := φ.comm_right
           induces := by
             have hφ := φ.induces
             unfold Solution.compare at hφ ⊢
             exact hφ }⟩

/-- Classifying a fibre element as an algebra extension preserves its compatibility equality. -/
private theorem ofFiber_class_mem (ζ : solutionExtFiber t f G c) :
    extOne_comap t f
        ((extensionEquiv (f ≫ t) G).symm (extensionEquiv (f ≫ t) G ζ.val)) =
      extOne_map (cPull t f c) (selfExtensionClass t) := by
  simpa [selfExtensionClass] using ζ.property

/-- Reconstruct a solution class from a compatible relative algebra extension class. -/
def ofFiber (ζ : solutionExtFiber t f G c) : IsoClass t f G c :=
  let P := fun q : IsoClass (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G) ↦
    extOne_comap t f ((extensionEquiv (f ≫ t) G).symm q) =
      extOne_map (cPull t f c) (selfExtensionClass t)
  (Quotient.hrecOn (motive := fun q ↦ P q → IsoClass t f G c)
    (extensionEquiv (f ≫ t) G ζ.val)
    (fun SB h ↦ isoClassMk (ofCompatibleIdentitySolution t f G c SB h))
    (by exact ofCompatibleIdentitySolution_congr t f G c))
    (by exact ofFiber_class_mem t f G c ζ)

/-- Compute a dependent quotient function at an identified representative. -/
private theorem fiber_hrecOn_apply {α : Sort*} {s : Setoid α}
    {P : Quotient s → Prop} {β : Sort*} {q : Quotient s} {a : α}
    {mk : ∀ a, P (Quotient.mk s a) → β}
    {hmk : ∀ a b, s.r a b → HEq (mk a) (mk b)}
    (e : q = Quotient.mk s a) (h : P q) :
    (Quotient.hrecOn (motive := fun q ↦ P q → β) q mk hmk) h =
      mk a (e ▸ h) := by
  subst q
  rfl

/-- The forgetful Ext¹ class of a reconstructed solution recovers the fibre element. -/
theorem toExtClass_ofFiber (ζ : solutionExtFiber t f G c) :
    toExtClass t f G c (ofFiber t f G c ζ) = ζ.val := by
  rcases ζ with ⟨ζ, hζ⟩
  obtain ⟨q, rfl⟩ := (extensionEquiv (f ≫ t) G).symm.surjective ζ
  revert hζ
  refine Quotient.inductionOn q ?_
  intro SB hζ
  dsimp only [ofFiber]
  erw [fiber_hrecOn_apply
    (P := fun q : IsoClass (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G) ↦
      extOne_comap t f ((extensionEquiv (f ≫ t) G).symm q) =
        extOne_map (cPull t f c) (selfExtensionClass t))
    (mk := fun SB h ↦ isoClassMk (ofCompatibleIdentitySolution t f G c SB h))
    (hmk := ofCompatibleIdentitySolution_congr t f G c)
    (a := SB) ((extensionEquiv (f ≫ t) G).apply_symm_apply _)]
  rfl

/-- The class of the underlying extension of a solution lies in the prescribed fibre. -/
theorem toExtClass_mem (p : IsoClass t f G c) :
    extOne_comap t f (toExtClass t f G c p) =
      extOne_map (cPull t f c) (selfExtensionClass t) := by
  refine Quotient.inductionOn p ?_
  intro sol
  letI := sol.i_isFirstOrder
  letI := (selfSolution t).i_isFirstOrder
  letI := (toIdentitySolution t f G c sol).i_isFirstOrder
  have hc : (pullbackPushforwardAdjunction f).homEquiv _ _ (cPull t f c) = c := by
    rw [cPull, ← Adjunction.homEquiv_counit]
    exact Equiv.apply_symm_apply _ c
  apply Eq.symm
  apply (fittingMap_nonempty_iff (cPull t f c)
    (selfSolution t) (toIdentitySolution t f G c sol)).mp
  refine ⟨{ hom := sol.f'
            comm_top := sol.commutes
            comm_right := by simp [selfSolution, Solution.of, toIdentitySolution]
            induces := ?_ }⟩
  unfold RelativeDiagram.ofIdentityBase
  dsimp only [selfSolution, Solution.of, toIdentitySolution]
  change kernelMapOf t f sol.i sol.i_isFirstOrder sol.f' sol.commutes =
    (Iso.refl (Hom.idealModule t)).hom ≫
      (pullbackPushforwardAdjunction f).homEquiv _ _ (cPull t f c) ≫
      (f _*).map sol.kernelIso.inv
  rw [hc, Iso.refl_hom, Category.id_comp]
  have hi := congrArg (fun k : Hom.idealModule t ⟶ (f _*).obj G ↦
    k ≫ (f _*).map sol.kernelIso.inv) sol.induces_c
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id] at hi
  have hleft := congrArg
    (fun k ↦ kernelMapOf t f sol.i sol.i_isFirstOrder sol.f' sol.commutes ≫ k)
    ((f _*).map_id (Hom.idealModule sol.i))
  exact (hleft.trans (Category.comp_id _)).symm.trans hi

/-- Reconstructing the extension class of a solution recovers its isomorphism class. -/
theorem ofFiber_toExtClass (p : IsoClass t f G c) :
    ofFiber t f G c ⟨toExtClass t f G c p, toExtClass_mem t f G c p⟩ = p := by
  refine Quotient.inductionOn p ?_
  intro sol
  change ofFiber t f G c
    ⟨(extensionEquiv (f ≫ t) G).symm (isoClassMk (toIdentitySolution t f G c sol)), _⟩ = _
  dsimp only [ofFiber]
  erw [fiber_hrecOn_apply
    (P := fun q : IsoClass (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G) ↦
      extOne_comap t f ((extensionEquiv (f ≫ t) G).symm q) =
        extOne_map (cPull t f c) (selfExtensionClass t))
    (mk := fun SB h ↦ isoClassMk (ofCompatibleIdentitySolution t f G c SB h))
    (hmk := ofCompatibleIdentitySolution_congr t f G c)
    (a := toIdentitySolution t f G c sol)
    ((extensionEquiv (f ≫ t) G).apply_symm_apply _)]
  rfl

/-- Solution classes are canonically equivalent to the Ext¹ fibre over the tautological class. -/
def isoClassFiberEquiv : IsoClass t f G c ≃ solutionExtFiber t f G c where
  toFun p := ⟨toExtClass t f G c p, toExtClass_mem t f G c p⟩
  invFun := ofFiber t f G c
  left_inv := ofFiber_toExtClass t f G c
  right_inv ζ := Subtype.ext (toExtClass_ofFiber t f G c ζ)

/-- The fibre equivalence sends a solution class to its Ext¹ class. -/
theorem isoClassFiberEquiv_apply (p : IsoClass t f G c) :
    (isoClassFiberEquiv t f G c p).val = toExtClass t f G c p := rfl

/-- The inverse fibre equivalence reconstructs the solution class. -/
theorem isoClassFiberEquiv_symm_apply (ζ : solutionExtFiber t f G c) :
    (isoClassFiberEquiv t f G c).symm ζ = ofFiber t f G c ζ := rfl

/-- Solutions exist if and only if the prescribed Ext¹ fibre is nonempty. -/
theorem isoClassFiberEquiv_nonempty_iff :
    Nonempty (IsoClass t f G c) ↔ Nonempty (solutionExtFiber t f G c) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨isoClassFiberEquiv t f G c p⟩
  · rintro ⟨ζ⟩
    exact ⟨(isoClassFiberEquiv t f G c).symm ζ⟩

end Solution
end AlgebraicGeometry.RingedSpace.Thickening
