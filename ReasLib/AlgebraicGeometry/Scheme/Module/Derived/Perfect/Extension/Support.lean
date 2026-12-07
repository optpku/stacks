module

public import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.TwoOpen
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Comparison.Support
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Basic
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction.Restriction
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MonoidalLinear
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.TwoOpen
import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback.EssentiallySurjective
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpace.Hom.IsFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace SupportedExtension

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Pretriangulated
open scoped AlgebraicGeometry ZeroObject

variable {X : Scheme.{u}}

/-- A closed subset of an affine scheme with quasi-compact complement has
finitely many global defining equations, including the empty-family case. -/
theorem exists_finite_zeroLocus [IsAffine X]
    (T : TopologicalSpace.Closeds X) (hT : IsCompact (T.compl : Set X)) :
    ∃ s : Finset Γ(X, ⊤), X.zeroLocus (s : Set Γ(X, ⊤)) = (T : Set X) := by
  classical
  let B := {f : Γ(X, ⊤) | (X.basicOpen f : Set X) ⊆ (T.compl : Set X)}
  have hcover : (T.compl : Set X) ⊆ ⋃ f : B, (X.basicOpen f.val : Set X) := by
    intro x hx
    obtain ⟨V, ⟨W, ⟨⟨f, rfl⟩, rfl⟩⟩, hxf, hf⟩ :=
      (AlgebraicGeometry.isBasis_basicOpen X).exists_subset_of_mem_open hx T.compl.isOpen
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover
    (fun f : B => (X.basicOpen f.val : Set X)) (fun f => (X.basicOpen f.val).isOpen) hcover
  refine ⟨s.image Subtype.val, ?_⟩
  ext x
  rw [Scheme.mem_zeroLocus_iff]
  change (∀ f ∈ s.image Subtype.val, x ∉ X.basicOpen f) ↔ x ∈ (T : Set X)
  constructor
  · intro hx
    by_contra hxt
    obtain ⟨f, hfs, hxf⟩ := Set.mem_iUnion₂.mp (hs hxt)
    exact hx f.val (Finset.mem_image.mpr ⟨f, hfs, rfl⟩) hxf
  · intro hx f hfs hxf
    obtain ⟨f, hfs, rfl⟩ := Finset.mem_image.mp hfs
    exact (f.property hxf) hx

/-- A sheaf killed by a global function is supported on its zero locus.
The stalk argument uses the specified sectionwise multiplication map. -/
theorem moduleSupportedOn_zeroLocus_of_mul_eq_zero
    (M : X.toRingedSpace.Modules) (f : Γ(X, ⊤))
    (hf : RingedSpace.GlobalSections.mul f M = 0) :
    RingedSpace.moduleSupportedOn (X.zeroLocus {f}) M := by
  intro x hx
  by_contra hxf
  have hxopen : x ∈ X.basicOpen f := by
    change x ∈ (X.basicOpen f : Set X)
    simpa only [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] using hxf
  have hu := (X.mem_basicOpen f x (by trivial)).mp hxopen
  obtain ⟨m, hm⟩ := (RingedSpace.mem_moduleSupport_iff M x).mp hx
  have hzero : (X.presheaf.germ ⊤ x (by trivial) f) • m = 0 := by
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
    have hs := congrArg (fun a : M ⟶ M => (a.val.app (Opposite.op U)).hom s) hf
    change ((RingedSpace.GlobalSections.restrict X.toRingedSpace U).hom f) •
      (show M.val.obj (Opposite.op U) from s) = 0 at hs
    have hg := congrArg (fun t => TopCat.Presheaf.germ M.val.presheaf U x hU t) hs
    rw [PresheafOfModules.germ_smul, map_zero] at hg
    change (X.presheaf.germ U x hU ((X.presheaf.map U.leTop.op) f)) •
      (TopCat.Presheaf.germ M.val.presheaf U x hU s) = 0 at hg
    rw [X.presheaf.germ_res_apply U.leTop x hU f] at hg
    exact hg
  rcases hu with ⟨a, ha⟩
  apply hm
  rw [← ha] at hzero
  have hz := congrArg (fun t => (↑a⁻¹ : X.presheaf.stalk x) • t) hzero
  simpa only [smul_smul, Units.inv_val, Units.inv_mul, one_smul, smul_zero] using hz

/-- A nilpotent scalar endomorphism forces cohomological support on its zero locus.
No finiteness hypothesis on the derived module is needed in this direction. -/
theorem supportedOn_zeroLocus_of_nilpotent
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (f : Γ(X, ⊤))
    (hf : ∃ n : ℕ, f ^ n • 𝟙 E = 0) :
    RingedSpace.ModuleDerived.IsSupportedOn E (X.zeroLocus {f}) := by
  obtain ⟨n, hn⟩ := hf
  intro i
  let H := DerivedCategory.homologyFunctor X.toRingedSpace.Modules i
  letI : H.Linear Γ(X, ⊤) := SupportNilpotence.derived_homologyFunctor_linear i
  have hi : f ^ n • 𝟙 (H.obj E) = 0 := by
    have hz := congrArg (fun a => H.map a) hn
    simpa only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] using hz
  have hM := moduleSupportedOn_zeroLocus_of_mul_eq_zero (H.obj E) (f ^ n) (by
    rwa [← RingedSpace.GlobalSections.smul_id_eq_mul])
  intro x hx
  have hxi := hM hx
  by_cases hn0 : n = 0
  · subst n
    have : False := by simpa [Scheme.zeroLocus_singleton] using hxi
    exact this.elim
  · simpa only [Scheme.zeroLocus_singleton, X.basicOpen_pow f (Nat.pos_of_ne_zero hn0)]
      using hxi

/-- The actual cochain cone of multiplication by a specified global section.
The complex, the scalar, and hence the cone differential are specified data. -/
noncomputable def scalarConeComplex
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) :
    CochainComplex X.toRingedSpace.Modules ℤ :=
  CochainComplex.mappingCone (g • 𝟙 K)

/-- The distinguished triangle of the specified scalar cone, localized from complexes. -/
noncomputable def scalarConeTriangle
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) :
    Triangle (RingedSpace.ModuleDerived X.toRingedSpace) :=
  DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (g • 𝟙 K))

@[simp]
theorem scalarConeTriangle_obj₃
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) :
    (scalarConeTriangle (X := X) K g).obj₃ =
      (DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
        (scalarConeComplex (X := X) K g) := rfl

@[simp]
theorem scalarConeTriangle_mor₁
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) :
    (scalarConeTriangle K g).mor₁ = DerivedCategory.Q.map (g • 𝟙 K) := rfl

theorem scalarConeTriangle_distinguished
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) :
    scalarConeTriangle K g ∈ distTriang _ :=
  DerivedCategory.mappingCone_triangle_distinguished _

/-- Multiplication by the defining scalar has square zero on its cone.
The factorization comes from exactness of the actual cone triangle. -/
theorem scalarCone_square_smul_id_eq_zero
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) :
    g ^ 2 • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
      (scalarConeComplex (X := X) K g)) = 0 := by
  let Δ := scalarConeTriangle K g
  have hΔ := scalarConeTriangle_distinguished K g
  have hfirst : Δ.mor₁ = g • 𝟙 (DerivedCategory.Q.obj K) := by
    change DerivedCategory.Q.map (g • 𝟙 K) = g • 𝟙 (DerivedCategory.Q.obj K)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  have hin : Δ.mor₂ ≫ (g • 𝟙 Δ.obj₃) = 0 := by
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp Δ.mor₂,
      ← Linear.smul_comp]
    change (g • 𝟙 (DerivedCategory.Q.obj K)) ≫ Δ.mor₂ = 0
    rw [← hfirst]
    exact comp_distTriang_mor_zero₁₂ Δ hΔ
  have hout : g • Δ.mor₃ = 0 := by
    have hz := comp_distTriang_mor_zero₃₁ Δ hΔ
    rw [hfirst, Functor.map_smul] at hz
    have hm := (shiftFunctor (RingedSpace.ModuleDerived X.toRingedSpace) (1 : ℤ)).map_id
      (DerivedCategory.Q.obj K)
    rw [hm, Linear.comp_smul] at hz
    have hc : Δ.mor₃ ≫ 𝟙 ((shiftFunctor
        (RingedSpace.ModuleDerived X.toRingedSpace) (1 : ℤ)).obj
        (DerivedCategory.Q.obj K)) = Δ.mor₃ := Category.comp_id Δ.mor₃
    rw [hc] at hz
    exact hz
  obtain ⟨a, ha⟩ := Δ.yoneda_exact₃ hΔ (g • 𝟙 Δ.obj₃) hin
  change g ^ 2 • 𝟙 Δ.obj₃ = 0
  rw [pow_two, mul_smul, ha, ← Linear.smul_comp, hout, zero_comp]

/-- An annihilating scalar on the input acquires at most twice its exponent on
any further scalar cone. This keeps earlier equations nilpotent during the iteration. -/
theorem scalarCone_preserves_nilpotence
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g f : Γ(X, ⊤)) (n : ℕ)
    (hn : f ^ n • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj K) = 0) :
    f ^ (n + n) • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
      (scalarConeComplex (X := X) K g)) = 0 := by
  let Δ := scalarConeTriangle K g
  have hΔ := scalarConeTriangle_distinguished K g
  have hin : Δ.mor₂ ≫ (f ^ n • 𝟙 Δ.obj₃) = 0 := by
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp Δ.mor₂,
      ← Linear.smul_comp]
    change (f ^ n • 𝟙 (DerivedCategory.Q.obj K)) ≫ Δ.mor₂ = 0
    rw [hn, zero_comp]
  have hshift : f ^ n • 𝟙 (Δ.obj₁⟦(1 : ℤ)⟧) = 0 := by
    change f ^ n • 𝟙 ((DerivedCategory.Q.obj K)⟦(1 : ℤ)⟧) = 0
    have hz := congrArg (fun a => (shiftFunctor
      (RingedSpace.ModuleDerived X.toRingedSpace) (1 : ℤ)).map a) hn
    simpa only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] using hz
  have hout : f ^ n • Δ.mor₃ = 0 := by
    rw [← Category.comp_id Δ.mor₃, ← Linear.comp_smul, hshift, comp_zero]
  obtain ⟨a, ha⟩ := Δ.yoneda_exact₃ hΔ (f ^ n • 𝟙 Δ.obj₃) hin
  change f ^ (n + n) • 𝟙 Δ.obj₃ = 0
  rw [pow_add, mul_smul, ha, ← Linear.smul_comp, hout, zero_comp]

/-- Finite scalar cones are formed in the order of the supplied list.
The empty list returns the original complex; no existence theorem selects any stage. -/
noncomputable def iteratedScalarConeComplex
    (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    List Γ(X, ⊤) → CochainComplex X.toRingedSpace.Modules ℤ
  | [] => K
  | g :: gs => iteratedScalarConeComplex (scalarConeComplex K g) gs

@[simp]
theorem iteratedScalarConeComplex_nil
    (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    iteratedScalarConeComplex K [] = K := rfl

@[simp]
theorem iteratedScalarConeComplex_cons
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) (gs : List Γ(X, ⊤)) :
    iteratedScalarConeComplex K (g :: gs) =
      iteratedScalarConeComplex (scalarConeComplex K g) gs := rfl

/-- A nilpotent scalar on the input stays nilpotent after any specified finite
sequence of scalar cones. -/
theorem iteratedScalarCone_preserves_nilpotence
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤)) (f : Γ(X, ⊤))
    (hK : ∃ n : ℕ, f ^ n • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj K) = 0) :
    ∃ n : ℕ, f ^ n • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
      (iteratedScalarConeComplex (X := X) K gs)) = 0 := by
  induction gs generalizing K with
  | nil => exact hK
  | cons g gs ih =>
    obtain ⟨n, hn⟩ := hK
    exact ih _ ⟨n + n, scalarCone_preserves_nilpotence K g f n hn⟩

/-- Every equation used to form a cone acts nilpotently on the final finite cone.
Later cones preserve its nilpotence rather than assuming that their splittings commute. -/
theorem iteratedScalarCone_scalar_nilpotent
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤))
    (f : Γ(X, ⊤)) (hf : f ∈ gs) :
    ∃ n : ℕ, f ^ n • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
      (iteratedScalarConeComplex (X := X) K gs)) = 0 := by
  induction gs generalizing K with
  | nil => simp at hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with hfg | hf
    · subst f
      exact iteratedScalarCone_preserves_nilpotence (scalarConeComplex K g) gs g
        ⟨2, scalarCone_square_smul_id_eq_zero K g⟩
    · exact ih _ hf

/-- The final finite cone is supported on the common zero locus of all the
specified equations. Earlier equations remain nilpotent through later cones. -/
theorem iteratedScalarCone_supportedOn_zeroLocus
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤)) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
        (iteratedScalarConeComplex (X := X) K gs))
      (X.zeroLocus {f | f ∈ gs}) := by
  intro i x hx
  rw [Scheme.mem_zeroLocus_iff]
  intro f hf
  have h := supportedOn_zeroLocus_of_nilpotent
    (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) f
    (iteratedScalarCone_scalar_nilpotent K gs f hf) i hx
  simpa only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq] using h

theorem scalarCone_isPerfect
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤))
    (hK : RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj K)) :
    RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj (scalarConeComplex K g)) :=
  RingedSpace.ModuleDerived.isPerfect_obj₃_of_distinguished_triangle
    (scalarConeTriangle K g) (scalarConeTriangle_distinguished K g) hK hK

theorem iteratedScalarCone_isPerfect
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤))
    (hK : RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj K)) :
    RingedSpace.ModuleDerived.IsPerfect
      (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) := by
  induction gs generalizing K with
  | nil => exact hK
  | cons g gs ih => exact ih _ (scalarCone_isPerfect K g hK)

/-- A scalar cone preserves every existing support condition on a perfect complex.
This is the preservation step; shrinking support to the zero locus of the scalar is separate. -/
theorem scalarCone_supportedOn
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤)) (T : Set X)
    (hK : RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj K))
    (hT : RingedSpace.ModuleDerived.IsSupportedOn (DerivedCategory.Q.obj K) T) :
    RingedSpace.ModuleDerived.IsSupportedOn
      (DerivedCategory.Q.obj (scalarConeComplex K g)) T := by
  exact ((RingedSpace.ModuleDerived.perfectSupportedOn T).ext_of_isTriangulatedClosed₃
    (scalarConeTriangle K g) (scalarConeTriangle_distinguished K g) ⟨hK, hT⟩ ⟨hK, hT⟩).2

theorem iteratedScalarCone_supportedOn
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤)) (T : Set X)
    (hK : RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj K))
    (hT : RingedSpace.ModuleDerived.IsSupportedOn (DerivedCategory.Q.obj K) T) :
    RingedSpace.ModuleDerived.IsSupportedOn
      (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) T := by
  induction gs generalizing K with
  | nil => exact hT
  | cons g gs ih =>
    exact ih _ (scalarCone_isPerfect K g hK) (scalarCone_supportedOn K g T hK hT)

/-- Under an exact functor, a scalar cone splits when the specified scalar map vanishes.
The isomorphism is only asserted in a proposition, never selected as a data definition. -/
theorem scalarCone_restriction_split
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : RingedSpace.ModuleDerived X.toRingedSpace ⥤ D)
    [H.CommShift ℤ] [H.IsTriangulated]
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g : Γ(X, ⊤))
    (hzero : H.map (DerivedCategory.Q.map (g • 𝟙 K)) = 0) :
    Nonempty (H.obj (DerivedCategory.Q.obj (scalarConeComplex K g)) ≅
      H.obj (DerivedCategory.Q.obj K) ⊞ (H.obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧) := by
  let Δ := H.mapTriangle.obj (scalarConeTriangle K g)
  have hΔ : Δ ∈ distTriang D := H.map_distinguished _ (scalarConeTriangle_distinguished K g)
  obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang
    Δ.rotate (rot_of_distTriang _ hΔ) (by
      change -(shiftFunctor D (1 : ℤ)).map (H.map (DerivedCategory.Q.map (g • 𝟙 K))) = 0
      rw [hzero, Functor.map_zero, neg_zero])
  exact ⟨e⟩

/-- The third component of a triangle endomorphism whose first two components
vanish has square zero. This also applies after restriction to an open subscheme. -/
theorem triangle_endomorphism_third_square_zero
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : Triangle D) (hT : T ∈ distTriang D) (a : T ⟶ T)
    (h₁ : a.hom₁ = 0) (h₂ : a.hom₂ = 0) : a.hom₃ ≫ a.hom₃ = 0 := by
  have hin : T.mor₂ ≫ a.hom₃ = 0 := by rw [a.comm₂, h₂, zero_comp]
  have hout : a.hom₃ ≫ T.mor₃ = 0 := by
    rw [← a.comm₃, h₁, Functor.map_zero, comp_zero]
  obtain ⟨b, hb⟩ := T.yoneda_exact₃ hT a.hom₃ hin
  calc
    a.hom₃ ≫ a.hom₃ = a.hom₃ ≫ (T.mor₃ ≫ b) := by rw [← hb]
    _ = 0 := by rw [← Category.assoc, hout, zero_comp]

/-- The specified scalar acts on all three vertices of a triangle.
This construction uses the linearity of the shift, with no choice of triangle maps. -/
noncomputable def scalarTriangleEndomorphism
    {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] [HasShift C ℤ] [(shiftFunctor C (1 : ℤ)).Linear R]
    (T : Triangle C) (r : R) : T ⟶ T :=
  Triangle.homMk _ _ (r • 𝟙 _) (r • 𝟙 _) (r • 𝟙 _)
    (by simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])
    (by simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])
    (by simp only [Functor.map_smul, CategoryTheory.Functor.map_id,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

/-- A scalar which vanishes on the first two mapped vertices has square zero
on the third mapped vertex. All scalar operations remain in the source category. -/
theorem triangle_mapped_scalar_third_square_zero
    {R : Type*} [CommRing R] {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [Linear R C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [(shiftFunctor C (1 : ℤ)).Linear R]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : C ⥤ D) [H.CommShift ℤ] [H.IsTriangulated] [H.PreservesZeroMorphisms]
    (T : Triangle C) (hT : T ∈ distTriang C) (r : R)
    (h₁ : H.map (r • 𝟙 T.obj₁) = 0) (h₂ : H.map (r • 𝟙 T.obj₂) = 0) :
    H.map (r ^ 2 • 𝟙 T.obj₃) = 0 := by
  let a := scalarTriangleEndomorphism T r
  have hsq := triangle_endomorphism_third_square_zero
    (H.mapTriangle.obj T) (H.map_distinguished T hT)
    (H.mapTriangle.map a) h₁ h₂
  change H.map (r • 𝟙 T.obj₃) ≫ H.map (r • 𝟙 T.obj₃) = 0 at hsq
  rw [← H.map_comp] at hsq
  simpa only [pow_two, mul_smul, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    using hsq

/-- Nilpotence on a restricted input survives another actual scalar cone.
The target needs no scalar structure: the scalar endomorphism is mapped from the source. -/
theorem scalarCone_preserves_mapped_nilpotence
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : RingedSpace.ModuleDerived X.toRingedSpace ⥤ D)
    [H.CommShift ℤ] [H.IsTriangulated] [H.PreservesZeroMorphisms]
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (g f : Γ(X, ⊤)) (n : ℕ)
    (hn : H.map (f ^ n • 𝟙 (DerivedCategory.Q.obj K)) = 0) :
    H.map (f ^ (n + n) • 𝟙 ((DerivedCategory.Q (C := X.toRingedSpace.Modules)).obj
      (scalarConeComplex (X := X) K g))) = 0 := by
  have hs := triangle_mapped_scalar_third_square_zero H
    (scalarConeTriangle (X := X) K g) (scalarConeTriangle_distinguished K g) (f ^ n) hn hn
  simpa only [scalarConeTriangle_obj₃, pow_two, ← pow_add] using hs

/-- The vanishing hypotheses for a specified finite sequence of actual scalar maps.
Each condition concerns the cone already constructed at that stage. -/
def ScalarMapsVanish
    {D : Type*} [Category* D]
    (H : RingedSpace.ModuleDerived X.toRingedSpace ⥤ D)
    [HasZeroMorphisms D] :
    CochainComplex X.toRingedSpace.Modules ℤ → List Γ(X, ⊤) → Prop
  | _, [] => True
  | K, g :: gs => H.map (DerivedCategory.Q.map (g • 𝟙 K)) = 0 ∧
      ScalarMapsVanish H (scalarConeComplex K g) gs

/-- The finite iteration retains the initial restricted object as an actual summand.
The complementary summands are assembled by binary biproducts at each step. -/
theorem iteratedScalarCone_restriction_split
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : RingedSpace.ModuleDerived X.toRingedSpace ⥤ D)
    [H.CommShift ℤ] [H.IsTriangulated]
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤))
    (hzero : ScalarMapsVanish H K gs) :
    ∃ R : D, Nonempty (H.obj (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) ≅
      H.obj (DerivedCategory.Q.obj K) ⊞ R) := by
  induction gs generalizing K with
  | nil => exact ⟨0, ⟨isoBiprodZero (isZero_zero D)⟩⟩
  | cons g gs ih =>
    obtain ⟨R, ⟨e⟩⟩ := ih (scalarConeComplex K g) hzero.2
    obtain ⟨e₀⟩ := scalarCone_restriction_split H K g hzero.1
    exact ⟨(H.obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ ⊞ R,
      ⟨e ≪≫ biprod.mapIso e₀ (Iso.refl R) ≪≫
        biprod.associator _ _ _⟩⟩

/-- Choose positive powers successively, doubling earlier nilpotence exponents
when passing through a cone. The common zero locus is unchanged and every restricted
scalar map used in the finite construction is zero. -/
theorem exists_scalarPowers_vanish
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : RingedSpace.ModuleDerived X.toRingedSpace ⥤ D)
    [H.CommShift ℤ] [H.IsTriangulated] [H.PreservesZeroMorphisms]
    (K : CochainComplex X.toRingedSpace.Modules ℤ) (gs : List Γ(X, ⊤))
    (hnil : ∀ f ∈ gs, ∃ n : ℕ, H.map (f ^ n • 𝟙 (DerivedCategory.Q.obj K)) = 0) :
    ∃ ps : List Γ(X, ⊤), ps.length = gs.length ∧
      X.zeroLocus {f | f ∈ ps} = X.zeroLocus {f | f ∈ gs} ∧ ScalarMapsVanish H K ps := by
  induction gs generalizing K with
  | nil => exact ⟨[], rfl, rfl, trivial⟩
  | cons g gs ih =>
    obtain ⟨n, hn⟩ := hnil g (by simp)
    have hn' : H.map (g ^ (n + 1) • 𝟙 (DerivedCategory.Q.obj K)) = 0 := by
      have heq : g ^ (n + 1) • 𝟙 (DerivedCategory.Q.obj K) =
          (g • 𝟙 _) ≫ (g ^ n • 𝟙 _) := by
        simp only [pow_succ, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul]
      rw [heq, H.map_comp, hn, comp_zero]
    obtain ⟨ps, hlen, hz, hps⟩ := ih (scalarConeComplex K (g ^ (n + 1))) (by
      intro f hf
      obtain ⟨m, hm⟩ := hnil f (by simp [hf])
      exact ⟨m + m, scalarCone_preserves_mapped_nilpotence H K (g ^ (n + 1)) f m hm⟩)
    refine ⟨g ^ (n + 1) :: ps, by simp only [List.length_cons, hlen], ?_, ?_, hps⟩
    · ext x
      have hxps : (∀ f ∈ ps, x ∉ X.basicOpen f) ↔ (∀ f ∈ gs, x ∉ X.basicOpen f) := by
        simpa only [Scheme.mem_zeroLocus_iff, Set.mem_setOf_eq] using
          (congrArg (fun Z : Set X => x ∈ Z) hz).to_iff
      simp only [Scheme.mem_zeroLocus_iff, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp]
      rw [X.basicOpen_pow g (Nat.succ_pos n), hxps]
    · simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using hn'

/-- The finite support-cutting construction, with its exact restricted nilpotence
input made explicit. It returns the actual iterated cochain cone, its perfectness and
closed support, and the surviving restricted summand. -/
theorem exists_supported_scalarCone_decomposition [IsAffine X]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : RingedSpace.ModuleDerived X.toRingedSpace ⥤ D)
    [H.CommShift ℤ] [H.IsTriangulated] [H.PreservesZeroMorphisms]
    (T : TopologicalSpace.Closeds X) (hT : IsCompact (T.compl : Set X))
    (K : CochainComplex X.toRingedSpace.Modules ℤ)
    (hK : RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj K))
    (hnil : ∀ f : Γ(X, ⊤), (T : Set X) ⊆ X.zeroLocus {f} →
      ∃ n : ℕ, H.map (f ^ n • 𝟙 (DerivedCategory.Q.obj K)) = 0) :
    ∃ gs : List Γ(X, ⊤),
      RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) ∧
      RingedSpace.ModuleDerived.IsSupportedOn
        (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) (T : Set X) ∧
      ∃ R : D, Nonempty (H.obj (DerivedCategory.Q.obj (iteratedScalarConeComplex K gs)) ≅
        H.obj (DerivedCategory.Q.obj K) ⊞ R) := by
  obtain ⟨s, hs⟩ := exists_finite_zeroLocus T hT
  have hslist : X.zeroLocus {f | f ∈ s.toList} = (T : Set X) := by
    have heq : {f | f ∈ s.toList} = (s : Set Γ(X, ⊤)) := by
      ext f
      simp only [Set.mem_setOf_eq, Finset.mem_toList, Finset.mem_coe]
    rw [heq]
    exact hs
  obtain ⟨gs, hlen, hgs, hvan⟩ := exists_scalarPowers_vanish H K s.toList (by
    intro f hf
    apply hnil f
    intro x hx
    have hx' : x ∈ X.zeroLocus (s : Set Γ(X, ⊤)) := hs.symm ▸ hx
    have hfs : f ∈ s := by simpa only [Finset.mem_toList] using hf
    have hxf := (Scheme.mem_zeroLocus_iff _ _ _).mp hx' f hfs
    simpa only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq] using hxf)
  refine ⟨gs, iteratedScalarCone_isPerfect K gs hK, ?_,
    iteratedScalarCone_restriction_split H K gs hvan⟩
  have hsupport := iteratedScalarCone_supportedOn_zeroLocus K gs
  rw [hgs, hslist] at hsupport
  exact hsupport

/-! The following small lemmas keep the local data used by the two-open step
explicit.  In particular, all restrictions below are the canonical derived
restriction owners, and the support sets are pulled back along the actual
open immersion. -/

theorem restriction_local_perfect_quasicoherent_supported
    {X : Scheme.{u}} (U : X.Opens)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj)
    (T : Set X)
    (hET : RingedSpace.ModuleDerived.IsSupportedOn E.obj T) :
    RingedSpace.ModuleDerived.IsPerfect
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj) ∧
      RingedSpace.ModuleDerived.IsSupportedOn
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj)
        (U.ι.base ⁻¹' T) ∧
      DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (X.toRingedSpace.restrict U.isOpenEmbedding))
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj) := by
  refine ⟨?_, ?_, ?_⟩
  · exact RingedSpace.OpenSubspace.Restriction.derived_isPerfect
      X.toRingedSpace U E.obj hE
  · exact RingedSpace.OpenSubspace.Restriction.derived_isSupportedOn
      X.toRingedSpace U E.obj T hET
  · exact AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.restriction_quasicoherent U E

def overlap_restriction_iso
    {X : Scheme.{u}} (U V : TopologicalSpace.Opens X.toRingedSpace.carrier)
    (E : RingedSpace.ModuleDerived X.toRingedSpace) :
    (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
      (show U ⊓ V ≤ U from inf_le_left)).obj
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E) ≅
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (show U ⊓ V ≤ V from inf_le_right)).obj
          ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E) :=
  (RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
      (show U ⊓ V ≤ U from inf_le_left)).app E ≪≫
    ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
      (show U ⊓ V ≤ V from inf_le_right)).app E).symm

theorem biprod_shift_isPerfect_supported
    {X : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (T : Set X) (hE : RingedSpace.ModuleDerived.IsPerfect E)
    (hET : RingedSpace.ModuleDerived.IsSupportedOn E T) :
    RingedSpace.ModuleDerived.IsPerfect (E ⊞ E⟦(1 : ℤ)⟧) ∧
      RingedSpace.ModuleDerived.IsSupportedOn (E ⊞ E⟦(1 : ℤ)⟧) T := by
  let S := RingedSpace.ModuleDerived.perfectSupportedOn (X := X.toRingedSpace) T
  have h₀ : S E := ⟨hE, hET⟩
  have h₁ : S (E⟦(1 : ℤ)⟧) := S.le_shift (1 : ℤ) E h₀
  have h₂ := S.ext_of_isTriangulatedClosed₂
    (CategoryTheory.Pretriangulated.binaryBiproductTriangle E (E⟦(1 : ℤ)⟧))
    (CategoryTheory.Pretriangulated.binaryBiproductTriangle_distinguished E
      (E⟦(1 : ℤ)⟧)) h₀ h₁
  exact ⟨h₂.1, h₂.2⟩

theorem perfect_of_two_open_restrictions
    {X : Scheme.{u}} (U V : TopologicalSpace.Opens X.toRingedSpace.carrier)
    (hUV : U ⊔ V = ⊤) (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hU : RingedSpace.ModuleDerived.IsPerfect
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E))
    (hV : RingedSpace.ModuleDerived.IsPerfect
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E)) :
    RingedSpace.ModuleDerived.IsPerfect E := by
  let I : Bool → TopologicalSpace.Opens X.toRingedSpace.carrier := fun b => b.casesOn U V
  have hI : TopologicalSpace.IsOpenCover I := by
    apply TopologicalSpace.IsOpenCover.mk
    change iSup I = ⊤
    rw [iSup_bool_eq]
    simpa [sup_comm] using hUV
  apply RingedSpace.ModuleDerived.isPerfect_of_restriction_isPerfect (U := I) hI
  intro b
  cases b
  · exact hU
  · exact hV

theorem restriction_moduleSupport_iff
    {X : Scheme.{u}} (U : X.Opens)
    (M : X.toRingedSpace.Modules) (x : U) :
    x ∈ RingedSpace.moduleSupport
        ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace U).obj M) ↔
      x.1 ∈ RingedSpace.moduleSupport M := by
  letI := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing
    X.toRingedSpace U
  let G := (SheafOfModules.toSheaf X.toRingedSpace.ringCatSheaf).obj M
  let S := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of U) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let e := TopCat.Sheaf.stalkPullbackIso U.inclusion' G x ≪≫
    S.mapIso ((U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).app G) ≪≫
      S.mapIso ((RingedSpace.OpenSubspace.restrictionToSheafIso
        X.toRingedSpace U).app M).symm
  rw [SheafOfModules.mem_support_iff, SheafOfModules.mem_support_iff]
  exact not_congr ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

theorem supported_of_two_open_restrictions
    {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (T : Set X)
    (hU : ∀ i : ℤ, RingedSpace.moduleSupportedOn (U.ι.base ⁻¹' T)
      ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace U).obj
        ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj E)))
    (hV : ∀ i : ℤ, RingedSpace.moduleSupportedOn (V.ι.base ⁻¹' T)
      ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace V).obj
        ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj E))) :
    RingedSpace.ModuleDerived.IsSupportedOn E T := by
  intro i x hx
  have hxcover : x ∈ (U : Set X) ∨ x ∈ (V : Set X) := by
    have hx' : x ∈ (U ⊔ V : X.Opens) := by
      rw [hUV]
      exact Set.mem_univ x
    change x ∈ (U : Set X) ∪ (V : Set X) at hx'
    simpa using hx'
  rcases hxcover with hxU | hxV
  · have hm := (restriction_moduleSupport_iff U
      ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj E)
      ⟨x, hxU⟩).mpr hx
    have hT := hU i hm
    exact hT
  · have hm := (restriction_moduleSupport_iff V
      ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj E)
      ⟨x, hxV⟩).mpr hx
    have hT := hV i hm
    exact hT

/-- Tensoring an object supported on a closed subset with any derived module
preserves its support. On the complementary open this is tensoring a zero object. -/
theorem tensor_supportedOn_closed
    (T : TopologicalSpace.Closeds X)
    (E I : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsSupportedOn E (T : Set X)) :
    RingedSpace.ModuleDerived.IsSupportedOn
      (CategoryTheory.MonoidalCategory.tensorObj E I) (T : Set X) := by
  let V : X.Opens := T.compl
  let j := V.ι
  let H := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI := RingedSpace.modulePullbackDerived.opensSiteMonoidal j.toShHom
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.2
  let c := RingedSpace.modulePullbackDerivedExactIso j.toShHom
  have hmem (M : X.toRingedSpace.Modules) (x : V) :
      x ∈ RingedSpace.moduleSupport ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace V).obj M) ↔
        x.1 ∈ RingedSpace.moduleSupport M := by
    letI := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X.toRingedSpace V
    let G := (SheafOfModules.toSheaf X.toRingedSpace.ringCatSheaf).obj M
    let S := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of V) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let e := TopCat.Sheaf.stalkPullbackIso V.inclusion' G x ≪≫
      S.mapIso ((V.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).app G) ≪≫
        S.mapIso ((RingedSpace.OpenSubspace.restrictionToSheafIso X.toRingedSpace V).app M).symm
    rw [SheafOfModules.mem_support_iff, SheafOfModules.mem_support_iff]
    exact not_congr ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩
  have hzero (q : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ q).obj (H.obj E)) := by
    have hM : IsZero ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace V).obj
        ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules q).obj E)) := by
      apply (RingedSpace.isZero_iff_stalkModuleCat_isZero _).mpr
      intro x
      apply ModuleCat.isZero_iff_subsingleton.mpr
      refine ⟨fun a b => ?_⟩
      have hm (m : RingedSpace.stalkModuleCat
          ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace V).obj
            ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules q).obj E)) x) : m = 0 := by
        by_contra hn
        have hx := (RingedSpace.mem_moduleSupport_iff
          (X := X.toRingedSpace.restrict V.isOpenEmbedding) _ x).mpr ⟨m, hn⟩
        exact x.2 (hE q ((hmem _ x).mp hx))
      exact (hm a).trans (hm b).symm
    exact hM.of_iso
      ((RingedSpace.OpenSubspace.Restriction.exact X.toRingedSpace V).homologyIso E q)
  have hIso : IsIso (0 : H.obj E ⟶ H.obj E) := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro q
    rw [Functor.map_zero]
    exact (isIsoZero_iff_source_target_isZero _ _).mpr ⟨hzero q, hzero q⟩
  have hz : IsZero (R.obj E) :=
    ((isIsoZero_iff_source_target_isZero (H.obj E) (H.obj E)).mp hIso).1.of_iso (c.app E).symm
  have ht : IsZero (R.obj (CategoryTheory.MonoidalCategory.tensorObj E I)) :=
    ((CategoryTheory.MonoidalCategory.tensorRight (R.obj I)).map_isZero hz).of_iso
      (Functor.Monoidal.μIso R E I).symm
  have hH : IsZero (H.obj (CategoryTheory.MonoidalCategory.tensorObj E I)) :=
    ht.of_iso (c.app _)
  intro q x hx
  by_contra hnot
  let xV : V := ⟨x, hnot⟩
  have hhom := (DerivedCategory.homologyFunctor _ q).map_isZero hH
  have hM := hhom.of_iso
    ((RingedSpace.OpenSubspace.Restriction.exact X.toRingedSpace V).homologyIso _ q).symm
  have hxV : xV ∈ RingedSpace.moduleSupport
      ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace V).obj
        ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules q).obj
          (CategoryTheory.MonoidalCategory.tensorObj E I))) :=
    (hmem _ xV).mpr hx
  have hs := (RingedSpace.isZero_iff_stalkModuleCat_isZero _).mp hM xV
  obtain ⟨m, hm⟩ := (RingedSpace.mem_moduleSupport_iff
    (X := X.toRingedSpace.restrict V.isOpenEmbedding) _ xV).mp hxV
  exact hm (@Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hs) m 0)

theorem tensor_supportedOn_closed_on_open
    {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (V : X.Opens)
    (Q₀ I : RingedSpace.ModuleDerived
      (X.toRingedSpace.restrict V.isOpenEmbedding))
    (hQ₀ : RingedSpace.ModuleDerived.IsSupportedOn Q₀
      (V.ι.base ⁻¹' (T : Set X))) :
    RingedSpace.ModuleDerived.IsSupportedOn
      (CategoryTheory.MonoidalCategory.tensorObj Q₀ I)
      (V.ι.base ⁻¹' (T : Set X)) := by
  let TV : TopologicalSpace.Closeds V.toScheme :=
    TopologicalSpace.Closeds.preimage T V.ι.continuous
  exact tensor_supportedOn_closed TV Q₀ I hQ₀

/-- Intrinsic nilpotence on a perfect restriction gives the exact mapped scalar
hypothesis consumed by the finite cone construction. -/
theorem restriction_scalar_nilpotent {U : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (T : TopologicalSpace.Closeds X)
    (K : CochainComplex X.toRingedSpace.Modules ℤ)
    (hK : RingedSpace.ModuleDerived.IsPerfect
      ((exactPullback j.toShHom).mapDerivedCategory.obj (DerivedCategory.Q.obj K)))
    (hKT : RingedSpace.ModuleDerived.IsSupportedOn
      ((exactPullback j.toShHom).mapDerivedCategory.obj (DerivedCategory.Q.obj K))
      (j.base ⁻¹' (T : Set X)))
    (f : Γ(X, ⊤)) (hf : (T : Set X) ⊆ X.zeroLocus {f}) :
    ∃ n : ℕ, (exactPullback j.toShHom).mapDerivedCategory.map
      (f ^ n • 𝟙 (DerivedCategory.Q.obj K)) = 0 := by
  letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  letI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated j
  let H := (exactPullback j.toShHom).mapDerivedCategory
  let M : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) :=
    ⟨H.obj (DerivedCategory.Q.obj K),
      ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hK.isPseudoCoherent⟩
  have hs : RingedSpace.ModuleDerived.IsSupportedOn M.obj
      (U.zeroLocus {j.appTop f}) := by
    intro i x hx
    have hxf := hf (hKT i hx)
    rw [Scheme.zeroLocus_singleton] at hxf ⊢
    exact fun hxopen => hxf
      (SetLike.ext_iff.mp (Scheme.preimage_basicOpen_top j f) x |>.mpr hxopen)
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (j.appTop f) (𝟙 M) hK hs
  refine ⟨n, ?_⟩
  rw [exact_mapDerivedCategory_smul (exactPullback j.toShHom).obj
    (f ^ n) (j.appTop (f ^ n)) (modulePullback_map_smul j (f ^ n)),
    CategoryTheory.Functor.map_id, map_pow]
  exact congrArg (fun a => a.hom) hn

end SupportedExtension

/-- A perfect derived module supported over the pullback of a closed subset along a
quasi-compact open immersion into an affine scheme admits a perfect extension supported on
that closed subset whose restriction is the biproduct of the module with its shift. -/
@[stacks 08EK]
theorem exists_supported_biprod_shift_extension {X U : Scheme.{u}} [IsAffine X]
    (T : TopologicalSpace.Closeds X) (hT : IsCompact (T.compl : Set X))
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : RingedSpace.ModuleDerived U.toRingedSpace)
    (hF : RingedSpace.ModuleDerived.IsPerfect F)
    (hF_support : RingedSpace.ModuleDerived.IsSupportedOn F (j.base ⁻¹' (T : Set X))) :
    ∃ (E : RingedSpace.ModuleDerived X.toRingedSpace)
      (e : (exactPullback j.toShHom).mapDerivedCategory.obj E ≅ F ⊞ F⟦(1 : ℤ)⟧),
      RingedSpace.ModuleDerived.IsPerfect E ∧
        RingedSpace.ModuleDerived.IsSupportedOn E (T : Set X) := by
  let H := (exactPullback j.toShHom).mapDerivedCategory
  -- Stabilize by finite free extension and take its complement-projector cone.
  obtain ⟨P, eP, hP⟩ := exists_biprod_shift_extension_of_isPerfect j F hF
  obtain ⟨K, eK, hK⟩ := hP
  have hKP : RingedSpace.ModuleDerived.IsPerfect (DerivedCategory.Q.obj K) :=
    ⟨K, Iso.refl _, hK⟩
  let e : H.obj (DerivedCategory.Q.obj K) ≅ F ⊞ F⟦(1 : ℤ)⟧ :=
    H.mapIso eK.symm ≪≫ eP
  let S := RingedSpace.ModuleDerived.perfectSupportedOn
    (X := U.toRingedSpace) (j.base ⁻¹' (T : Set X))
  have hF' : S F := ⟨hF, hF_support⟩
  have hlocal : S (H.obj (DerivedCategory.Q.obj K)) :=
    S.prop_of_iso e.symm (S.ext_of_isTriangulatedClosed₂
      (CategoryTheory.Pretriangulated.binaryBiproductTriangle F (F⟦(1 : ℤ)⟧))
      (CategoryTheory.Pretriangulated.binaryBiproductTriangle_distinguished _ _)
      hF' (S.le_shift (1 : ℤ) F hF'))
  obtain ⟨gs, hC, hCT, R, ⟨eC⟩⟩ :=
    SupportedExtension.exists_supported_scalarCone_decomposition H T hT K hKP
      (SupportedExtension.restriction_scalar_nilpotent j T K hlocal.1 hlocal.2)
  let C : RingedSpace.ModuleDerived X.toRingedSpace :=
    DerivedCategory.Q.obj (SupportedExtension.iteratedScalarConeComplex (X := X) K gs)
  let B := F⟦(1 : ℤ)⟧ ⊞ R
  let e' : H.obj C ≅ F ⊞ B :=
    eC ≪≫ biprod.mapIso e (Iso.refl R) ≪≫ biprod.associator _ _ _
  let Cq : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨C, ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hC.isPseudoCoherent⟩
  let α : (OpenImmersion.pullback j).obj Cq ⟶ (OpenImmersion.pullback j).obj Cq :=
    ⟨e'.hom ≫ biprod.map (0 : F ⟶ F) (𝟙 B) ≫ e'.inv⟩
  obtain ⟨I, hI, hCI, β, γ, hβ, hw⟩ :=
    exists_tensorFactorization_of_isPerfect j Cq Cq hC α
  have hCIT : RingedSpace.ModuleDerived.IsSupportedOn (tensorObj Cq I).obj (T : Set X) :=
    (RingedSpace.ModuleDerived.supportedOn (X := X.toRingedSpace) (T : Set X)).prop_of_iso
      (tensorObjIsoTensor Cq I).symm
      (SupportedExtension.tensor_supportedOn_closed T C I.obj hCT)
  have hβ' : IsIso (H.map β.hom) := by
    letI := hβ
    change IsIso ((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).ι.map
        ((OpenImmersion.pullback j).map β))
    infer_instance
  let eβ : H.obj (tensorObj Cq I).obj ≅ H.obj C :=
    @asIso _ _ _ _ (H.map β.hom) hβ'
  have hw' : H.map β.hom ≫
      (e'.hom ≫ biprod.map (0 : F ⟶ F) (𝟙 B) ≫ e'.inv) = H.map γ.hom :=
    congrArg (fun f => f.hom) hw
  obtain ⟨E, i, p, hE⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle γ.hom
  let Δ := CategoryTheory.Pretriangulated.Triangle.mk γ.hom i p
  have hET := (RingedSpace.ModuleDerived.perfectSupportedOn (X := X.toRingedSpace)
    (T : Set X)).ext_of_isTriangulatedClosed₃ Δ hE ⟨hCI, hCIT⟩ ⟨hC, hCT⟩
  obtain ⟨eE⟩ := cone_of_complement_projector F B (H.mapTriangle.obj Δ)
    (H.map_distinguished Δ hE) (eβ ≪≫ e') e' (by
      change H.map γ.hom ≫ e'.hom =
        (H.map β.hom ≫ e'.hom) ≫ biprod.map (0 : F ⟶ F) (𝟙 B)
      rw [← hw']
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact ⟨E, eE, hET⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tensor factorization extends the map from a supported stabilized source over an
affine scheme, while retaining its specified restriction isomorphism. -/
theorem exists_supported_biprod_shift_map_extension {X U : Scheme.{u}} [IsAffine X]
    (T : TopologicalSpace.Closeds X) (hT : IsCompact (T.compl : Set X))
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.ModuleDerived U.toRingedSpace)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (j.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj E.obj) :
    ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
      (e : (exactPullback j.toShHom).mapDerivedCategory.obj R ≅ P ⊞ P⟦(1 : ℤ)⟧)
      (β : R ⟶ E.obj),
      RingedSpace.ModuleDerived.IsPerfect R ∧
      RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X) ∧
      (exactPullback j.toShHom).mapDerivedCategory.map β = e.hom ≫ biprod.fst ≫ α := by
  let H := (exactPullback j.toShHom).mapDerivedCategory
  obtain ⟨Q, eQ, hQ, hQT⟩ := exists_supported_biprod_shift_extension T hT j P hP hPT
  let Qq : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨Q, ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hQ.isPseudoCoherent⟩
  let a : (OpenImmersion.pullback j).obj Qq ⟶ (OpenImmersion.pullback j).obj E :=
    ⟨eQ.hom ≫ biprod.fst ≫ α⟩
  obtain ⟨I, hI, hQI, b, γ, hb, hw⟩ :=
    exists_tensorFactorization_of_isPerfect j Qq E hQ a
  have hRT : RingedSpace.ModuleDerived.IsSupportedOn (tensorObj Qq I).obj
      (T : Set X) :=
    (RingedSpace.ModuleDerived.supportedOn (X := X.toRingedSpace) (T : Set X)).prop_of_iso
      (tensorObjIsoTensor Qq I).symm
      (SupportedExtension.tensor_supportedOn_closed T Q I.obj hQT)
  have hb' : IsIso (H.map b.hom) := by
    letI := hb
    change IsIso ((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).ι.map
        ((OpenImmersion.pullback j).map b))
    infer_instance
  let eb : H.obj (tensorObj Qq I).obj ≅ H.obj Q :=
    @asIso _ _ _ _ (H.map b.hom) hb'
  refine ⟨(tensorObj Qq I).obj, eb ≪≫ eQ, γ.hom, hQI, hRT, ?_⟩
  have hw' : H.map b.hom ≫ (eQ.hom ≫ biprod.fst ≫ α) = H.map γ.hom :=
    congrArg (fun f => f.hom) hw
  simpa only [eb, Iso.trans_hom, asIso_hom, Category.assoc] using hw'.symm

section TwoOpenStep

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace RingedSpace.OpenSubspace.Restriction
open RingedSpace.ModuleDerived.Gluing.TwoOpen

namespace SupportedExtension

/-- Support can be checked on a cover, using the stalk comparison for restriction. -/
theorem support_of_openCover {X : RingedSpace.{u}} {ι : Type*}
    (O : ι → TopologicalSpace.Opens X.carrier) (hO : IsOpenCover O)
    (K : RingedSpace.ModuleDerived X) (T : Set X)
    (hK : ∀ i, RingedSpace.ModuleDerived.IsSupportedOn
      ((RingedSpace.moduleRestrictionToOpenDerived X (O i)).obj K)
      ((X.ofRestrict (O i).isOpenEmbedding).hom.base ⁻¹' T)) :
    RingedSpace.ModuleDerived.IsSupportedOn K T := by
  intro q x hx
  obtain ⟨i, hi⟩ := hO.exists_mem x
  have hs : RingedSpace.moduleSupportedOn
      ((X.ofRestrict (O i).isOpenEmbedding).hom.base ⁻¹' T)
      ((RingedSpace.moduleRestrictionToOpen X (O i)).obj
        ((DerivedCategory.homologyFunctor X.Modules q).obj K)) :=
    (RingedSpace.moduleSupportedOn _).prop_of_iso
      ((exact X (O i)).homologyIso K q) (hK i q)
  exact hs ((mem_support_restriction_iff (O i) _ ⟨x, hi⟩).mpr hx)

/-- Exact pullback between nested opens preserves perfectness and the support bound. -/
theorem between_perfect_supported {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U)
    (P : RingedSpace.ModuleDerived U.toScheme.toRingedSpace) (T : Set U)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P T) :
    RingedSpace.ModuleDerived.IsPerfect ((derivedBetween X.toRingedSpace h).obj P) ∧
    RingedSpace.ModuleDerived.IsSupportedOn ((derivedBetween X.toRingedSpace h).obj P)
      ((X.homOfLE h).base ⁻¹' T) := by
  let j := X.homOfLE h
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.2
  let e : (RingedSpace.modulePullbackDerived j.toShHom).obj P ≅
      (derivedBetween X.toRingedSpace h).obj P :=
    ((RingedSpace.modulePullbackDerivedExactIso j.toShHom).app P).symm ≪≫
      (OpenImmersion.restrictionBetweenIso h).app P
  exact ⟨(RingedSpace.modulePullbackDerived_isPerfect j.toShHom P hP).of_iso e,
    (RingedSpace.ModuleDerived.supportedOn _).prop_of_iso e
      (RingedSpace.ClosedSubset.InverseImage.derivedPullback_supported j.toShHom P T hPT)⟩

/-- On an affine open of a quasi-separated scheme, the restricted closed support
still has quasi-compact complement. Global quasi-compactness is not needed. -/
theorem affine_restriction_compl_isCompact {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (V : X.Opens) (hV : IsAffineOpen V) (T : TopologicalSpace.Closeds X)
    (hT : IsCompact (T.compl : Set X)) :
    IsCompact ((TopologicalSpace.Closeds.preimage T V.ι.continuous).compl : Set V) := by
  letI : IsAffine V.toScheme := hV
  exact V.ι.isCompact_preimage hT

/-- Restricting from `U` to the actual overlap pulls the ambient support back to
`U ⊓ V`, rather than treating a subset of `X` as a subset of `U`. -/
theorem intersection_perfect_supported {X : Scheme.{u}} (U V : X.Opens)
    (P : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U) (T : Set X)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (U.ι.base ⁻¹' T)) :
    RingedSpace.ModuleDerived.IsPerfect
        ((RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
          (show U ⊓ V ≤ U from inf_le_left)).obj P) ∧
      RingedSpace.ModuleDerived.IsSupportedOn
        ((RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
          (show U ⊓ V ≤ U from inf_le_left)).obj P)
        ((U ⊓ V).ι.base ⁻¹' T) := by
  obtain ⟨hF, hFT⟩ := between_perfect_supported (show U ⊓ V ≤ U from inf_le_left)
    P (U.ι.base ⁻¹' T) hP hPT
  refine ⟨hF, ?_⟩
  convert hFT using 1
  ext x
  change (U ⊓ V).ι x ∈ T ↔ U.ι ((X.homOfLE
    (show U ⊓ V ≤ U from inf_le_left)) x) ∈ T
  simp only [Scheme.homOfLE_apply, Scheme.Opens.ι_apply]

/-- Derived support is local on a two-open cover. The homology comparison
transports derived restriction to restriction of each cohomology sheaf. -/
theorem isSupportedOn_iff_two_open_restrictions {X : Scheme.{u}}
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (T : Set X) :
    RingedSpace.ModuleDerived.IsSupportedOn E T ↔
      RingedSpace.ModuleDerived.IsSupportedOn
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E)
        (U.ι.base ⁻¹' T) ∧
      RingedSpace.ModuleDerived.IsSupportedOn
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E)
        (V.ι.base ⁻¹' T) := by
  constructor
  · intro hE
    exact ⟨RingedSpace.OpenSubspace.Restriction.derived_isSupportedOn
      X.toRingedSpace U E T hE,
      RingedSpace.OpenSubspace.Restriction.derived_isSupportedOn X.toRingedSpace V E T hE⟩
  · rintro ⟨hU, hV⟩
    apply supported_of_two_open_restrictions U V hUV E T
    · intro q
      exact (RingedSpace.moduleSupportedOn _).prop_of_iso
        ((RingedSpace.OpenSubspace.Restriction.exact X.toRingedSpace U).homologyIso E q)
        (hU q)
    · intro q
      exact (RingedSpace.moduleSupportedOn _).prop_of_iso
        ((RingedSpace.OpenSubspace.Restriction.exact X.toRingedSpace V).homologyIso E q)
        (hV q)

/-- Local supported data for the affine side of a two-open extension.
The overlap isomorphism uses the inverse of the specified restricted tensor-factorization
map, and its compatibility follows from that factorization equation. No cover assumption
is needed until these local data are glued. -/
theorem exists_supported_twoOpen_local_data {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (U V : X.Opens) (hU : IsCompact (U : Set X)) (hV : IsAffineOpen V)
    (T : Closeds X) (hT : IsCompact (T.compl : Set X))
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (U.ι.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback U.ι.toShHom).mapDerivedCategory.obj E.obj) :
    ∃ (B : RingedSpace.moduleDerivedOnOpen X.toRingedSpace V)
      (c : (derivedBetween X.toRingedSpace (show U ⊓ V ≤ U from inf_le_left)).obj
          (P ⊞ P⟦(1 : ℤ)⟧) ≅
        (derivedBetween X.toRingedSpace (show U ⊓ V ≤ V from inf_le_right)).obj B)
      (b : B ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj),
      RingedSpace.ModuleDerived.IsPerfect B ∧
      RingedSpace.ModuleDerived.IsSupportedOn B (V.ι.base ⁻¹' (T : Set X)) ∧
      AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen.Compatible c (biprod.fst ≫ α) b := by
  letI : IsAffine V.toScheme := hV
  let W : X.Opens := U ⊓ V
  letI : CompactSpace W := isCompact_iff_compactSpace.mp
    (QuasiSeparatedSpace.inter_isCompact (U : Set X) (V : Set X)
      U.isOpen hU V.isOpen hV.isCompact)
  let j := X.homOfLE (show W ≤ V from inf_le_right)
  let l := derivedBetween X.toRingedSpace (show W ≤ U from inf_le_left)
  let r := derivedBetween X.toRingedSpace (show W ≤ V from inf_le_right)
  let RV := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V
  let TV : Closeds V := ⟨V.ι.base ⁻¹' (T : Set X), T.isClosed.preimage V.ι.continuous⟩
  have hTV : IsCompact (TV.compl : Set V) := affine_restriction_compl_isCompact V hV T hT
  let EV : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent V.toScheme :=
    ⟨RV.obj E.obj, OpenImmersion.restriction_quasicoherent V E⟩
  letI : l.Additive := derivedBetweenAdditive X.toRingedSpace _
  let F := l.obj P
  obtain ⟨hF, hFT⟩ := between_perfect_supported (show W ≤ U from inf_le_left)
    P (U.ι.base ⁻¹' (T : Set X)) hP hPT
  have hFTV : RingedSpace.ModuleDerived.IsSupportedOn F (j.base ⁻¹' (TV : Set V)) := by
    convert hFT using 1
    ext x
    change V.ι ((X.homOfLE (show W ≤ V from inf_le_right)) x) ∈ (T : Set X) ↔
      U.ι ((X.homOfLE (show W ≤ U from inf_le_left)) x) ∈ (T : Set X)
    simp only [Scheme.homOfLE_apply, Scheme.Opens.ι_apply]
  let overlap := AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen.overlapIso U V E.obj
  let cj := OpenImmersion.restrictionBetweenIso (show W ≤ V from inf_le_right)
  let αW : F ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj EV.obj :=
    l.map α ≫ overlap.hom ≫ (cj.app EV.obj).inv
  letI : PreservesBinaryBiproduct P (P⟦(1 : ℤ)⟧) l :=
    preservesBinaryBiproduct_of_preservesBiproduct l P (P⟦(1 : ℤ)⟧)
  let d : l.obj (P ⊞ P⟦(1 : ℤ)⟧) ≅ F ⊞ F⟦(1 : ℤ)⟧ :=
    l.mapBiprod P (P⟦(1 : ℤ)⟧) ≪≫
      biprod.mapIso (Iso.refl F) ((l.commShiftIso (1 : ℤ)).app P)
  have hd : d.hom ≫ biprod.fst = l.map (biprod.fst : P ⊞ P⟦(1 : ℤ)⟧ ⟶ P) := by
    simp [d]
    exact Category.comp_id _
  -- First extend the stabilized source; then factor the specified map by tensoring.
  let H := (exactPullback j.toShHom).mapDerivedCategory
  obtain ⟨Q₀, eQ₀, hQ₀, hQ₀T⟩ :=
    exists_supported_biprod_shift_extension TV hTV j F hF hFTV
  let Qq : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty V.toScheme.toRingedSpace) :=
    ⟨Q₀, ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hQ₀.isPseudoCoherent⟩
  let eB₀ := eQ₀ ≪≫ d.symm
  let a₀ : (OpenImmersion.pullback j).obj Qq ⟶ (OpenImmersion.pullback j).obj EV :=
    ⟨eB₀.hom ≫ l.map (biprod.fst ≫ α) ≫ overlap.hom ≫ (cj.app EV.obj).inv⟩
  obtain ⟨I, hI, hB, β₀, γ₀, hβ₀, hfactor⟩ :=
    exists_tensorFactorization_of_isPerfect j Qq EV hQ₀ a₀
  let B := (tensorObj Qq I).obj
  have hBT : RingedSpace.ModuleDerived.IsSupportedOn B (TV : Set V) :=
    (RingedSpace.ModuleDerived.supportedOn (X := V.toScheme.toRingedSpace)
      (TV : Set V)).prop_of_iso (tensorObjIsoTensor Qq I).symm
      (tensor_supportedOn_closed TV Q₀ I.obj hQ₀T)
  have hβ₀' : IsIso (H.map β₀.hom) := by
    letI := hβ₀
    change IsIso ((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty W.toScheme.toRingedSpace)).ι.map
        ((OpenImmersion.pullback j).map β₀))
    infer_instance
  let eβ₀ : H.obj B ≅ H.obj Q₀ := @asIso _ _ _ _ (H.map β₀.hom) hβ₀'
  let b : B ⟶ EV.obj := γ₀.hom
  let e : r.obj B ≅ l.obj (P ⊞ P⟦(1 : ℤ)⟧) :=
    (cj.app B).symm ≪≫ eβ₀ ≪≫ eB₀
  have he : r.map b = e.hom ≫ l.map (biprod.fst ≫ α) ≫ overlap.hom := by
    have hn := cj.hom.naturality b
    change H.map b ≫ (cj.app EV.obj).hom = (cj.app B).hom ≫ r.map b at hn
    have hw : H.map β₀.hom ≫
        (eB₀.hom ≫ l.map (biprod.fst ≫ α) ≫ overlap.hom ≫ (cj.app EV.obj).inv) =
        H.map γ₀.hom := congrArg (fun f => f.hom) hfactor
    apply (cancel_epi (cj.app B).hom).mp
    rw [← hn, ← hw]
    simp only [e, eβ₀, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hc : AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen.Compatible e.symm (biprod.fst ≫ α) b := by
    constructor
    change e.inv ≫ r.map b = l.map (biprod.fst ≫ α) ≫ overlap.hom
    rw [he]
    simp only [Iso.inv_hom_id_assoc]
  exact ⟨B, e.symm, b, hB, hBT, hc⟩

end SupportedExtension

open SupportedExtension

/-- The supported extension step for adjoining one affine open. -/
@[stacks 09IM "single affine-open extension step"]
theorem exists_supported_retract_extension_of_twoOpen {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (U V : X.Opens) (hU : IsCompact (U : Set X)) (hV : IsAffineOpen V)
    (hUV : U ⊔ V = ⊤) (T : Closeds X) (hT : IsCompact (T.compl : Set X))
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (U.ι.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback U.ι.toShHom).mapDerivedCategory.obj E.obj) :
    ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
      (hR : RingedSpace.ModuleDerived.IsPerfect R)
      (hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X))
      (β : R ⟶ E.obj)
      (r : Retract P ((exactPullback U.ι.toShHom).mapDerivedCategory.obj R)),
      r.i ≫ (exactPullback U.ι.toShHom).mapDerivedCategory.map β = α := by
  letI : IsAffine V.toScheme := hV
  let W : X.Opens := U ⊓ V
  letI : CompactSpace W := isCompact_iff_compactSpace.mp
    (QuasiSeparatedSpace.inter_isCompact (U : Set X) (V : Set X)
      U.isOpen hU V.isOpen hV.isCompact)
  let j := X.homOfLE (show W ≤ V from inf_le_right)
  let l := derivedBetween X.toRingedSpace (show W ≤ U from inf_le_left)
  let r := derivedBetween X.toRingedSpace (show W ≤ V from inf_le_right)
  let RV := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V
  let TV : Closeds V := ⟨V.ι.base ⁻¹' (T : Set X), T.isClosed.preimage V.ι.continuous⟩
  have hTV : IsCompact (TV.compl : Set V) := affine_restriction_compl_isCompact V hV T hT
  let EV : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent V.toScheme :=
    ⟨RV.obj E.obj, OpenImmersion.restriction_quasicoherent V E⟩
  letI : l.Additive := derivedBetweenAdditive X.toRingedSpace _
  let F := l.obj P
  obtain ⟨hF, hFT⟩ := between_perfect_supported (show W ≤ U from inf_le_left)
    P (U.ι.base ⁻¹' (T : Set X)) hP hPT
  have hFTV : RingedSpace.ModuleDerived.IsSupportedOn F (j.base ⁻¹' (TV : Set V)) := by
    convert hFT using 1
    ext x
    change V.ι ((X.homOfLE (show W ≤ V from inf_le_right)) x) ∈ (T : Set X) ↔
      U.ι ((X.homOfLE (show W ≤ U from inf_le_left)) x) ∈ (T : Set X)
    simp only [Scheme.homOfLE_apply, Scheme.Opens.ι_apply]
  let overlap := overlapIso U V E.obj
  let cj := OpenImmersion.restrictionBetweenIso (show W ≤ V from inf_le_right)
  let αW : F ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj EV.obj :=
    l.map α ≫ overlap.hom ≫ (cj.app EV.obj).inv
  obtain ⟨B, eB, b, hB, hBT, hb⟩ :=
    exists_supported_biprod_shift_map_extension TV hTV j EV F hF hFTV αW
  letI : PreservesBinaryBiproduct P (P⟦(1 : ℤ)⟧) l :=
    preservesBinaryBiproduct_of_preservesBiproduct l P (P⟦(1 : ℤ)⟧)
  let d : l.obj (P ⊞ P⟦(1 : ℤ)⟧) ≅ F ⊞ F⟦(1 : ℤ)⟧ :=
    l.mapBiprod P (P⟦(1 : ℤ)⟧) ≪≫
      biprod.mapIso (Iso.refl F) ((l.commShiftIso (1 : ℤ)).app P)
  have hd : d.hom ≫ biprod.fst = l.map (biprod.fst : P ⊞ P⟦(1 : ℤ)⟧ ⟶ P) := by
    simp [d]
    exact Category.comp_id _
  have hdi : d.inv ≫ l.map (biprod.fst : P ⊞ P⟦(1 : ℤ)⟧ ⟶ P) = biprod.fst := by
    rw [← hd, Iso.inv_hom_id_assoc]
  have hdi_assoc := reassoc_of% hdi
  let e : r.obj B ≅ l.obj (P ⊞ P⟦(1 : ℤ)⟧) :=
    (cj.app B).symm ≪≫ eB ≪≫ d.symm
  have he : r.map b = e.hom ≫ l.map (biprod.fst ≫ α) ≫ overlap.hom := by
    have hn := cj.hom.naturality b
    change (exactPullback j.toShHom).mapDerivedCategory.map b ≫ (cj.app EV.obj).hom =
      (cj.app B).hom ≫ r.map b at hn
    apply (cancel_epi (cj.app B).hom).mp
    rw [← hn, hb]
    simp only [e, αW, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
      Category.assoc, Iso.hom_inv_id_assoc, hdi_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hc : Compatible e.symm (biprod.fst ≫ α) b := by
    constructor
    change e.inv ≫ r.map b = l.map (biprod.fst ≫ α) ≫ overlap.hom
    rw [he]
    simp only [Iso.inv_hom_id_assoc]
  obtain ⟨R, eU, eV, hglue⟩ :=
    RingedSpace.ModuleDerived.Gluing.TwoOpen.existsObj U V hUV
      (P ⊞ P⟦(1 : ℤ)⟧) B e.symm
  obtain ⟨β, hβU, hβV⟩ :=
    RingedSpace.ModuleDerived.Gluing.TwoOpen.existsHom U V hUV eU eV hglue
      (biprod.fst ≫ α) b hc
  let ret : Retract P ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj R) :=
    { i := biprod.inl ≫ eU.inv
      r := eU.hom ≫ biprod.fst
      retract := by simp [Category.assoc] }
  let S := RingedSpace.ModuleDerived.perfectSupportedOn
    (X := U.toScheme.toRingedSpace) (U.ι.base ⁻¹' (T : Set X))
  have hA : S (P ⊞ P⟦(1 : ℤ)⟧) :=
    S.ext_of_isTriangulatedClosed₂
      (Pretriangulated.binaryBiproductTriangle P (P⟦(1 : ℤ)⟧))
      (Pretriangulated.binaryBiproductTriangle_distinguished _ _)
      ⟨hP, hPT⟩ (S.le_shift (1 : ℤ) P ⟨hP, hPT⟩)
  let O : Bool → X.Opens := fun t => if t then U else V
  have hO : IsOpenCover O := by
    simpa [IsOpenCover, O, iSup_bool_eq] using hUV
  have hR : RingedSpace.ModuleDerived.IsPerfect R := by
    apply RingedSpace.ModuleDerived.isPerfect_of_restrict_isPerfect O hO R
    intro t
    cases t
    · exact hB.of_iso eV.symm
    · exact RingedSpace.ModuleDerived.IsPerfect.of_iso hA.1 eU.symm
  have hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X) := by
    apply (isSupportedOn_iff_two_open_restrictions U V hUV R (T : Set X)).mpr
    exact ⟨(RingedSpace.ModuleDerived.supportedOn _).prop_of_iso eU.symm hA.2,
      (RingedSpace.ModuleDerived.supportedOn _).prop_of_iso eV.symm hBT⟩
  refine ⟨R, hR, hRT, β, ret, ?_⟩
  change (biprod.inl ≫ eU.inv) ≫
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map β = α
  rw [hβU]
  simp [Category.assoc]

end TwoOpenStep

section CompactOpenExtension

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace SupportedExtension

/-- A fully faithful functor reflects a retract together with its map to a fixed target.
The morphism preimages come from the supplied explicit fully faithful structure. -/
private theorem retract_preimage_of_comparison
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    (F : C ⥤ D) (hF : F.FullyFaithful) (H : B ⥤ C) (K : B ⥤ D)
    (e : H ⋙ F ≅ K) (P : C) (R E : B)
    (α : P ⟶ H.obj E) (β : R ⟶ E)
    (r : Retract (F.obj P) (K.obj R))
    (hw : r.i ≫ K.map β = F.map α ≫ (e.app E).hom) :
    ∃ r' : Retract P (H.obj R), r'.i ≫ H.map β = α := by
  let r' : Retract P (H.obj R) :=
    { i := hF.preimage (r.i ≫ (e.app R).inv)
      r := hF.preimage ((e.app R).hom ≫ r.r)
      retract := hF.map_injective (by simp [Functor.map_comp, Category.assoc]) }
  refine ⟨r', hF.map_injective ?_⟩
  change F.map (hF.preimage (r.i ≫ (e.app R).inv) ≫ H.map β) = F.map α
  rw [Functor.map_comp, hF.map_preimage]
  have hn := e.inv.naturality β
  change K.map β ≫ (e.app E).inv = (e.app R).inv ≫ F.map (H.map β) at hn
  rw [Category.assoc, ← hn, ← Category.assoc, hw]
  simp

/-- Transfer an extension from the actual open image to the original open immersion.
The equivalence is built from pullback along the native open-image isomorphism and its inverse. -/
private theorem extension_from_open_image {X U : Scheme.{u}}
    (T : TopologicalSpace.Closeds X) (j : U ⟶ X) [IsOpenImmersion j]
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.ModuleDerived U.toRingedSpace)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (j.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj E.obj)
    (hex : ∀ (Q : RingedSpace.ModuleDerived j.opensRange.toScheme.toRingedSpace),
      RingedSpace.ModuleDerived.IsPerfect Q →
      RingedSpace.ModuleDerived.IsSupportedOn Q (j.opensRange.ι.base ⁻¹' (T : Set X)) →
      ∀ a : Q ⟶ (exactPullback j.opensRange.ι.toShHom).mapDerivedCategory.obj E.obj,
      ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
        (hR : RingedSpace.ModuleDerived.IsPerfect R)
        (hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X))
        (β : R ⟶ E.obj)
        (r : Retract Q ((exactPullback j.opensRange.ι.toShHom).mapDerivedCategory.obj R)),
        r.i ≫ (exactPullback j.opensRange.ι.toShHom).mapDerivedCategory.map β = a) :
    ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
      (hR : RingedSpace.ModuleDerived.IsPerfect R)
      (hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X))
      (β : R ⟶ E.obj)
      (r : Retract P ((exactPullback j.toShHom).mapDerivedCategory.obj R)),
      r.i ≫ (exactPullback j.toShHom).mapDerivedCategory.map β = α := by
  let e := j.isoOpensRange
  let F := (OpenImmersion.exactPullback e.inv).mapDerivedCategory
  let G := (OpenImmersion.exactPullback e.hom).mapDerivedCategory
  let η : 𝟭 (RingedSpace.ModuleDerived U.toRingedSpace) ≅ F ⋙ G :=
    (OpenImmersion.exactPullbackIdIso U).symm ≪≫
      (OpenImmersion.exactPullbackCongr e.hom_inv_id).symm ≪≫
        OpenImmersion.exactPullbackCompIso e.hom e.inv
  let ε : G ⋙ F ≅ 𝟭 (RingedSpace.ModuleDerived j.opensRange.toScheme.toRingedSpace) :=
    (OpenImmersion.exactPullbackCompIso e.inv e.hom).symm ≪≫
      OpenImmersion.exactPullbackCongr e.inv_hom_id ≪≫
        OpenImmersion.exactPullbackIdIso j.opensRange.toScheme
  let hF : F.FullyFaithful := (CategoryTheory.Equivalence.mk F G η ε).fullyFaithfulFunctor
  let H := (OpenImmersion.exactPullback j).mapDerivedCategory
  let K := (OpenImmersion.exactPullback j.opensRange.ι).mapDerivedCategory
  let d : H ⋙ F ≅ K :=
    (OpenImmersion.exactPullbackCompIso e.inv j).symm ≪≫
      OpenImmersion.exactPullbackCongr (Scheme.Hom.isoOpensRange_inv_comp j)
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback e.inv.toShHom) :=
    (OpenImmersion.exactPullback e.inv).property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pullback e.inv.toShHom) :=
    (OpenImmersion.exactPullback e.inv).property.2
  let c := (RingedSpace.modulePullbackDerivedExactIso e.inv.toShHom).app P
  have hQ : RingedSpace.ModuleDerived.IsPerfect (F.obj P) :=
    (RingedSpace.modulePullbackDerived_isPerfect e.inv.toShHom P hP).of_iso c.symm
  have hQT : RingedSpace.ModuleDerived.IsSupportedOn (F.obj P)
      (j.opensRange.ι.base ⁻¹' (T : Set X)) := by
    have hs : RingedSpace.ModuleDerived.IsSupportedOn (F.obj P)
        (e.inv.base ⁻¹' (j.base ⁻¹' (T : Set X))) :=
      (RingedSpace.ModuleDerived.supportedOn _).prop_of_iso c.symm
        (RingedSpace.ClosedSubset.InverseImage.derivedPullback_supported e.inv.toShHom P
          (j.base ⁻¹' (T : Set X)) hPT)
    have he : e.inv.base ⁻¹' (j.base ⁻¹' (T : Set X)) =
        j.opensRange.ι.base ⁻¹' (T : Set X) := by
      ext x
      change j (e.inv x) ∈ (T : Set X) ↔ j.opensRange.ι x ∈ (T : Set X)
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.isoOpensRange_inv_comp]
    exact he ▸ hs
  obtain ⟨R, hR, hRT, β, r, hw⟩ := hex (F.obj P) hQ hQT
    (F.map α ≫ (d.app E.obj).hom)
  obtain ⟨r', hr'⟩ := retract_preimage_of_comparison F hF H K d P R E.obj α β r hw
  exact ⟨R, hR, hRT, β, r', hr'⟩

/-- The proved two-open extension step also applies to an open immersion whose source
is presented independently of its open image. -/
private theorem twoOpen_immersion {X U : Scheme.{u}} [QuasiSeparatedSpace X]
    (T : TopologicalSpace.Closeds X) (hT : IsCompact (T.compl : Set X))
    (j : U ⟶ X) [IsOpenImmersion j] (hU : IsCompact (j.opensRange : Set X))
    (V : X.Opens) (hV : IsAffineOpen V) (hcover : j.opensRange ⊔ V = ⊤)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.ModuleDerived U.toRingedSpace)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (j.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj E.obj) :
    ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
      (hR : RingedSpace.ModuleDerived.IsPerfect R)
      (hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X))
      (β : R ⟶ E.obj)
      (r : Retract P ((exactPullback j.toShHom).mapDerivedCategory.obj R)),
      r.i ≫ (exactPullback j.toShHom).mapDerivedCategory.map β = α := by
  apply extension_from_open_image T j E P hP hPT α
  intro Q hQ hQT a
  exact exists_supported_retract_extension_of_twoOpen j.opensRange V hU hV hcover
    T hT E Q hQ hQT a

open TopologicalSpace RingedSpace.OpenSubspace.Restriction

/-- Express the extension equation using the canonical restriction between nested opens. -/
private theorem between_extension_comparison {X : Scheme.{u}} {W Y : X.Opens}
    (h : W ≤ Y) (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (R : RingedSpace.moduleDerivedOnOpen X.toRingedSpace W)
    (Q : RingedSpace.moduleDerivedOnOpen X.toRingedSpace Y)
    (a : R ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).obj E)
    (b : Q ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace Y).obj E)
    (r : Retract R ((exactPullback (X.homOfLE h).toShHom).mapDerivedCategory.obj Q))
    (hr : r.i ≫ (exactPullback (X.homOfLE h).toShHom).mapDerivedCategory.map b =
      a ≫ (OpenImmersion.restrictionCompIso h).inv.app E) :
    ∃ r' : Retract R ((derivedBetween X.toRingedSpace h).obj Q),
      r'.i ≫ (derivedBetween X.toRingedSpace h).map b ≫
        (derivedCompIso X.toRingedSpace h).hom.app E = a := by
  let c := OpenImmersion.restrictionBetweenIso h
  let r' := r.trans (Retract.ofIso (c.app Q))
  refine ⟨r', ?_⟩
  have hc : (OpenImmersion.restrictionCompIso h).hom.app E =
      (c.app _).hom ≫ (derivedCompIso X.toRingedSpace h).hom.app E := by
    simp [OpenImmersion.restrictionCompIso, OpenImmersion.restrictionIso, c]
  have hn := c.hom.naturality b
  change (exactPullback (X.homOfLE h).toShHom).mapDerivedCategory.map b ≫
      (c.app _).hom = (c.app Q).hom ≫ (derivedBetween X.toRingedSpace h).map b at hn
  change (r.i ≫ (c.app Q).hom) ≫ (derivedBetween X.toRingedSpace h).map b ≫
    (derivedCompIso X.toRingedSpace h).hom.app E = a
  calc
    _ = r.i ≫ ((c.app Q).hom ≫ (derivedBetween X.toRingedSpace h).map b) ≫
        (derivedCompIso X.toRingedSpace h).hom.app E := by simp only [Category.assoc]
    _ = r.i ≫ ((exactPullback (X.homOfLE h).toShHom).mapDerivedCategory.map b ≫
        (c.app _).hom) ≫ (derivedCompIso X.toRingedSpace h).hom.app E := by rw [hn]
    _ = (r.i ≫ (exactPullback (X.homOfLE h).toShHom).mapDerivedCategory.map b) ≫
        (OpenImmersion.restrictionCompIso h).hom.app E := by rw [hc]; simp only [Category.assoc]
    _ = a := by rw [hr]; simp

/-- Compose two extension steps. Associativity of the canonical restriction comparisons
ensures that the composed retract still realizes the original map. -/
private theorem compose_between_extensions {X : Scheme.{u}} {U W Y : X.Opens}
    (hUW : U ≤ W) (hWY : W ≤ Y)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (P : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (R : RingedSpace.moduleDerivedOnOpen X.toRingedSpace W)
    (Q : RingedSpace.moduleDerivedOnOpen X.toRingedSpace Y)
    (α : P ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E)
    (a : R ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).obj E)
    (b : Q ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace Y).obj E)
    (r : Retract P ((derivedBetween X.toRingedSpace hUW).obj R))
    (s : Retract R ((derivedBetween X.toRingedSpace hWY).obj Q))
    (hr : r.i ≫ (derivedBetween X.toRingedSpace hUW).map a ≫
      (derivedCompIso X.toRingedSpace hUW).hom.app E = α)
    (hs : s.i ≫ (derivedBetween X.toRingedSpace hWY).map b ≫
      (derivedCompIso X.toRingedSpace hWY).hom.app E = a) :
    ∃ t : Retract P ((derivedBetween X.toRingedSpace (hUW.trans hWY)).obj Q),
      t.i ≫ (derivedBetween X.toRingedSpace (hUW.trans hWY)).map b ≫
        (derivedCompIso X.toRingedSpace (hUW.trans hWY)).hom.app E = α := by
  let L := derivedBetween X.toRingedSpace hUW
  let M := derivedBetween X.toRingedSpace hWY
  let N := derivedBetween X.toRingedSpace (hUW.trans hWY)
  let c := derivedBetweenCompIso X.toRingedSpace hUW hWY
  let t := (r.trans (s.map L)).trans (Retract.ofIso (c.app Q))
  refine ⟨t, ?_⟩
  have hn := c.hom.naturality b
  change L.map (M.map b) ≫ (c.app _).hom = (c.app Q).hom ≫ N.map b at hn
  have hn_assoc := reassoc_of% hn
  have hc : L.map ((derivedCompIso X.toRingedSpace hWY).hom.app E) ≫
        (derivedCompIso X.toRingedSpace hUW).hom.app E =
      (c.app _).hom ≫ (derivedCompIso X.toRingedSpace (hUW.trans hWY)).hom.app E := by
    have h := congrArg (fun e => e.hom.app E)
      (derivedCompIso_associativity X.toRingedSpace hUW hWY)
    simpa [L, c] using h
  change ((r.i ≫ L.map s.i) ≫ (c.app Q).hom) ≫ N.map b ≫
    (derivedCompIso X.toRingedSpace (hUW.trans hWY)).hom.app E = α
  calc
    _ = r.i ≫ L.map (s.i ≫ M.map b) ≫ (c.app _).hom ≫
        (derivedCompIso X.toRingedSpace (hUW.trans hWY)).hom.app E := by
      simp only [Functor.map_comp, Category.assoc]
      rw [hn_assoc]
    _ = r.i ≫ L.map (s.i ≫ M.map b) ≫
        L.map ((derivedCompIso X.toRingedSpace hWY).hom.app E) ≫
        (derivedCompIso X.toRingedSpace hUW).hom.app E := by rw [← hc]
    _ = r.i ≫ L.map ((s.i ≫ M.map b) ≫
        (derivedCompIso X.toRingedSpace hWY).hom.app E) ≫
          (derivedCompIso X.toRingedSpace hUW).hom.app E := by
      simp only [Functor.map_comp, Category.assoc]
    _ = r.i ≫ L.map a ≫ (derivedCompIso X.toRingedSpace hUW).hom.app E :=
      congrArg (fun f => r.i ≫ L.map f ≫ (derivedCompIso X.toRingedSpace hUW).hom.app E)
        ((Category.assoc s.i (M.map b) _).trans hs)
    _ = α := hr

end SupportedExtension

open SupportedExtension
open TopologicalSpace RingedSpace.OpenSubspace.Restriction

/-- Adjoin finitely many affine opens to the given compact open. Each step uses the
affine two-open extension, and the top-open equivalence returns an object on the ambient scheme. -/
private theorem exists_extension_on_open {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (U : X.Opens) (hU : IsCompact (U : Set X))
    (T : Closeds X) (hT : IsCompact (T.compl : Set X))
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hPT : RingedSpace.ModuleDerived.IsSupportedOn P (U.ι.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback U.ι.toShHom).mapDerivedCategory.obj E.obj) :
    ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
      (hR : RingedSpace.ModuleDerived.IsPerfect R)
      (hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X))
      (β : R ⟶ E.obj)
      (r : Retract P ((exactPullback U.ι.toShHom).mapDerivedCategory.obj R)),
      r.i ≫ (exactPullback U.ι.toShHom).mapDerivedCategory.map β = α := by
  let Q : X.Opens → Prop := fun S => ∀ (W : X.Opens) (hUW : U ≤ W), W = U ⊔ S →
    ∃ (R : RingedSpace.moduleDerivedOnOpen X.toRingedSpace W)
      (hR : RingedSpace.ModuleDerived.IsPerfect R)
      (hRT : RingedSpace.ModuleDerived.IsSupportedOn R (W.ι.base ⁻¹' (T : Set X)))
      (a : R ⟶ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).obj E.obj)
      (r : Retract P ((derivedBetween X.toRingedSpace hUW).obj R)),
      r.i ≫ (derivedBetween X.toRingedSpace hUW).map a ≫
        (derivedCompIso X.toRingedSpace hUW).hom.app E.obj = α
  have hbot : Q ⊥ := by
    intro W hUW he
    have hW : W = U := he.trans (sup_bot_eq U)
    subst hW
    let c := derivedBetweenIdIso X.toRingedSpace W
    refine ⟨P, hP, hPT, α, Retract.ofIso (c.app P).symm, ?_⟩
    have hc : (derivedCompIso X.toRingedSpace (le_refl W)).hom.app E.obj =
        (c.app _).hom := by
      simpa [c] using congrArg (fun e => e.hom.app E.obj)
        (derivedCompIso_right_unit X.toRingedSpace W)
    change (c.app P).inv ≫ _ = α
    rw [hc]
    have hn : (derivedBetween X.toRingedSpace hUW).map α ≫
        (c.app ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).obj E.obj)).hom =
        (c.app P).hom ≫ α := c.hom.naturality α
    exact (congrArg (fun f => (c.app P).inv ≫ f) hn).trans
      ((c.app P).inv_hom_id_assoc α)
  have hstep (S : X.Opens) (hS : IsCompact (S : Set X)) (V : X.affineOpens)
      (hQ : Q S) : Q (S ⊔ V.1) := by
    intro Z hUZ hZ
    subst Z
    obtain ⟨R, hR, hRT, a, r, hr⟩ := hQ (U ⊔ S) le_sup_left rfl
    let W : X.Opens := U ⊔ S
    let Y : X.Opens := U ⊔ (S ⊔ V.1)
    have hWY : W ≤ Y := sup_le le_sup_left (le_sup_of_le_right le_sup_left)
    let k := X.homOfLE hWY
    letI : CompactSpace W := isCompact_iff_compactSpace.mp (hU.union hS)
    letI : CompactSpace Y := isCompact_iff_compactSpace.mp (hU.union (hS.union V.2.isCompact))
    letI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated Y.ι
    let TY : Closeds Y := Closeds.preimage T Y.ι.continuous
    have hTY : IsCompact (TY.compl : Set Y) := Y.ι.isCompact_preimage hT
    let EY : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent Y.toScheme :=
      ⟨(RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace Y).obj E.obj,
        OpenImmersion.restriction_quasicoherent Y E⟩
    have hRk : RingedSpace.ModuleDerived.IsSupportedOn R (k.base ⁻¹' (TY : Set Y)) := by
      convert hRT using 1
      ext x
      change Y.ι (k x) ∈ (T : Set X) ↔ W.ι x ∈ (T : Set X)
      simp only [k, Scheme.homOfLE_apply, Scheme.Opens.ι_apply]
    let VY : Y.toScheme.Opens := Y.ι ⁻¹ᵁ V.1
    have hVY : IsAffineOpen VY := V.2.preimage_of_isOpenImmersion Y.ι (by
      simpa only [Scheme.Opens.opensRange_ι] using
        (le_sup_of_le_right le_sup_right : V.1 ≤ Y))
    have hkrange : IsCompact (k.opensRange : Set Y) := by
      change IsCompact (Set.range k)
      exact isCompact_range k.continuous
    have hcover : k.opensRange ⊔ VY = ⊤ := by
      rw [Scheme.opensRange_homOfLE]
      apply top_unique
      intro x hx
      change (x.1 ∈ U ∨ x.1 ∈ S) ∨ x.1 ∈ V.1
      exact or_assoc.mpr x.2
    obtain ⟨R', hR', hRT', b, s, hs⟩ := twoOpen_immersion TY hTY k hkrange VY hVY hcover
      EY R hR hRk (a ≫ (OpenImmersion.restrictionCompIso hWY).inv.app E.obj)
    obtain ⟨s', hs'⟩ := between_extension_comparison hWY E.obj R R' a b s hs
    obtain ⟨r', hr'⟩ := compose_between_extensions (show U ≤ W from le_sup_left) hWY
      E.obj P R R' α a b r s' hr hs'
    exact ⟨R', hR', hRT', b, r', hr'⟩
  have htop := compact_open_induction_on (P := Q) ⊤ isCompact_univ hbot hstep
  obtain ⟨R₀, hR₀, hRT₀, a, r₀, hr₀⟩ := htop ⊤ le_top (sup_top_eq U).symm
  let e := derivedTopEquivalence X.toRingedSpace
  let R := e.inverse.obj R₀
  let c := e.counitIso.app R₀
  let β : R ⟶ E.obj := e.fullyFaithfulFunctor.preimage (c.hom ≫ a)
  have hβ : (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace ⊤).map β =
      c.hom ≫ a := e.fullyFaithfulFunctor.map_preimage _
  let L := derivedBetween X.toRingedSpace (show U ≤ ⊤ from le_top)
  let d := derivedCompIso X.toRingedSpace (show U ≤ ⊤ from le_top)
  let r := r₀.trans (Retract.ofIso ((L.mapIso c).symm ≪≫ d.app R))
  let O : Unit → X.Opens := fun _ => ⊤
  have hO : IsOpenCover O := by simp [O, IsOpenCover]
  have hR : RingedSpace.ModuleDerived.IsPerfect R := by
    apply RingedSpace.ModuleDerived.isPerfect_of_restrict_isPerfect O hO R
    intro i
    exact hR₀.of_iso c.symm
  have hRT : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X) := by
    apply support_of_openCover O hO R (T : Set X)
    intro i
    exact (RingedSpace.ModuleDerived.supportedOn _).prop_of_iso c.symm hRT₀
  refine ⟨R, hR, hRT, β, r, ?_⟩
  have hn := d.hom.naturality β
  change L.map ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace ⊤).map β) ≫
    (d.app E.obj).hom = (d.app R).hom ≫
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map β at hn
  change (r₀.i ≫ (L.map c.inv ≫ (d.app R).hom)) ≫
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map β = α
  calc
    _ = r₀.i ≫ L.map (c.inv ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace ⊤).map β) ≫
          (d.app E.obj).hom := by
      simp only [Functor.map_comp, Category.assoc]
      rw [hn]
    _ = r₀.i ≫ L.map a ≫ (d.app E.obj).hom := by rw [hβ]; simp
    _ = α := hr₀

end CompactOpenExtension

/-- A map from a perfect derived module supported over the pullback of a closed subset
along a quasi-compact open immersion extends from a retract of the restriction of a
globally perfect derived module supported on that closed subset. -/
theorem exists_supported_retract_extension {X U : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (T : TopologicalSpace.Closeds X)
    (hT : IsCompact (T.compl : Set X)) (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X)
    (P : RingedSpace.ModuleDerived U.toRingedSpace)
    (hP : RingedSpace.ModuleDerived.IsPerfect P)
    (hP_support : RingedSpace.ModuleDerived.IsSupportedOn P (j.base ⁻¹' (T : Set X)))
    (α : P ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj E.obj) :
    ∃ (R : RingedSpace.ModuleDerived X.toRingedSpace)
      (hR : RingedSpace.ModuleDerived.IsPerfect R)
      (hR_support : RingedSpace.ModuleDerived.IsSupportedOn R (T : Set X))
      (β : R ⟶ E.obj)
      (r : CategoryTheory.Retract P
        ((exactPullback j.toShHom).mapDerivedCategory.obj R)),
      r.i ≫ (exactPullback j.toShHom).mapDerivedCategory.map β = α := by
  letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  have hU : IsCompact (j.opensRange : Set X) := by
    change IsCompact (Set.range j)
    exact isCompact_range j.continuous
  apply SupportedExtension.extension_from_open_image T j E P hP hP_support α
  intro Q hQ hQT a
  exact exists_extension_on_open j.opensRange hU T hT E Q hQ hQT a

/-- A perfect derived module on a quasi-compact open subscheme of a quasi-compact,
quasi-separated scheme is a retract of the restriction of a globally perfect derived
module. -/
theorem exists_retract_extension_of_isPerfect {X U : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (P : RingedSpace.ModuleDerived U.toRingedSpace)
    (hP : RingedSpace.ModuleDerived.IsPerfect P) :
    ∃ R : RingedSpace.ModuleDerived X.toRingedSpace,
      RingedSpace.ModuleDerived.IsPerfect R ∧
        Nonempty (CategoryTheory.Retract P
          ((exactPullback j.toShHom).mapDerivedCategory.obj R)) := by
  let E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent X := structureSheaf X
  have hT : IsCompact ((⊤ : TopologicalSpace.Closeds X).compl : Set X) := by
    simpa using (isCompact_empty : IsCompact (∅ : Set X))
  have hP_support : RingedSpace.ModuleDerived.IsSupportedOn P
      (j.base ⁻¹' (⊤ : Set X)) := by
    intro i x hx
    trivial
  obtain ⟨R, hR, _, β, r, _⟩ :=
    exists_supported_retract_extension (T := (⊤ : TopologicalSpace.Closeds X)) hT j E P
      hP hP_support (0 : P ⟶ (exactPullback j.toShHom).mapDerivedCategory.obj E.obj)
  exact ⟨R, hR, ⟨r⟩⟩

end AlgebraicGeometry.Scheme.DerivedQCoh
