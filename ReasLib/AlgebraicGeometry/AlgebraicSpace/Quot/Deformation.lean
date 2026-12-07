module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Obstruction
public import ReasLib.Algebra.Homology.ShortComplex.Splitting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Deformation.QuotientColumn
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Deformation.KernelColumn

/-!
# Hom-action on first-order lifts of quotient points

Along a first-order thickening `T ⊂ T'`, the group
`Hom_{O_{X_T}}(K, Q ⊗_{O_T} J)` acts on kernel-identified lifts of a quotient
point of `F_T`. The subsheaf `K'_φ ⊂ F_{T'}` is the equalizer, inside `π⁻¹(K)`,
of `preimageToKernelRestrict` against `preimageFst ≫ i_* φ` followed by
`Q ⊗_{O_T} J ↪ ker(Q' ⟶ i_* Q)`, included into `F_{T'}` by `preimageSnd`.

The same quotient deformation construction extends to arbitrary ringed topoi once
the ideal-tensor and scalar-change comparisons for quotient kernels are available.
The splitting arithmetic is independent of the geometric setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- `preimageToHomKernelRestrict` is `preimageFst ≫ i_* φ` followed by
`Q ⊗_{O_T} J ↪ ker(Q' ⟶ i_* Q)`. -/
theorem preimageToHomKernelRestrict_eq (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    preimageToHomKernelRestrict f F h hF x x' hx φ =
      preimageFst f F h hF x ≫
        (Modules.pushforward (fiberMap f h)).map φ ≫
          tensorIdealToKernelRestrict f F h hF x x' hx :=
  rfl

/-- The subsheaf `K'_φ ⊂ F_{T'}` as the equalizer, inside `π⁻¹(K)`, of the image
in `Q'` against `φ(k) ∈ Q ⊗_{O_T} J ⊂ Q'`. -/
def kernelOfHom (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    (fiber f σ').Modules :=
  equalizer
    (preimageToKernelRestrict f F h hF x x' hx)
    (preimageToHomKernelRestrict f F h hF x x' hx φ)

/-- The inclusion `K'_φ ⟶ F_{T'}`, as the equalizer inclusion into `π⁻¹(K)`
followed by `preimageSnd`. -/
def kernelOfHom_arrow (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    kernelOfHom f F h hF x x' hx φ ⟶ fiberF f F σ' :=
  equalizer.ι
      (preimageToKernelRestrict f F h hF x x' hx)
      (preimageToHomKernelRestrict f F h hF x x' hx φ) ≫
    preimageSnd f F h hF x

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion `K'_φ ⟶ F_{T'}` is a monomorphism. -/
theorem mono_kernelOfHom_arrow (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    Mono (kernelOfHom_arrow f F h hF x x' hx φ) :=
  by
  letI : HasPullback
      ((Modules.pushforward (fiberMap f h)).map (kernel.ι x.map))
      (unitToPushforward f F h) :=
    HasLimitsOfShape.has_limit (C := (fiber f σ').Modules) _
  letI : Mono (preimageSnd f F h hF x) := by
    dsimp only [preimageSnd]
    infer_instance
  unfold kernelOfHom_arrow
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Membership in `K'_φ ⊂ F_{T'}` is the local-section condition: a morphism
`s` factors through `kernelOfHom_arrow` iff its image in `F_T` is a section `k`
of `K` and its image in `Q'` is the section `φ(k)` of `Q ⊗_{O_T} J`. -/
theorem mem_kernelOfHom (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x)
    {U : (fiber f σ').Modules} (s : U ⟶ fiberF f F σ') :
    (∃ t : U ⟶ kernelOfHom f F h hF x x' hx φ,
        t ≫ kernelOfHom_arrow f F h hF x x' hx φ = s) ↔
      ∃ k : U ⟶ (Modules.pushforward (fiberMap f h)).obj (kernel x.map),
        s ≫ unitToPushforward f F h =
            k ≫ (Modules.pushforward (fiberMap f h)).map (kernel.ι x.map) ∧
          s ≫ x'.map =
            k ≫ (Modules.pushforward (fiberMap f h)).map φ ≫
              tensorIdealToKernelRestrict f F h hF x x' hx ≫
                kernel.ι (restrictQuotient f F h x x' hx) :=
  by
    letI : HasPullback
        ((Modules.pushforward (fiberMap f h)).map (kernel.ι x.map))
        (unitToPushforward f F h) :=
      HasLimitsOfShape.has_limit (C := (fiber f σ').Modules) _
    constructor
    · rintro ⟨t, rfl⟩
      let a := t ≫ equalizer.ι
        (preimageToKernelRestrict f F h hF x x' hx)
        (preimageToHomKernelRestrict f F h hF x x' hx φ)
      refine ⟨a ≫ preimageFst f F h hF x, ?_, ?_⟩
      · change (a ≫ preimageSnd f F h hF x) ≫ _ = _
        simpa only [preimageSnd, preimageFst, Category.assoc] using
          congrArg (fun z => a ≫ z) (Limits.pullback.condition.symm)
      · have he := congrArg
          (fun z => t ≫ z ≫ kernel.ι (restrictQuotient f F h x x' hx))
          (equalizer.condition (preimageToKernelRestrict f F h hF x x' hx)
            (preimageToHomKernelRestrict f F h hF x x' hx φ))
        simpa only [kernelOfHom_arrow, a, preimageToKernelRestrict,
          preimageToHomKernelRestrict, Category.assoc, kernel.lift_ι] using he
    · rintro ⟨k, hk, hs⟩
      let a : U ⟶ preimageModule f F h hF x := Limits.pullback.lift k s hk.symm
      have ha : a ≫ preimageToKernelRestrict f F h hF x x' hx =
          a ≫ preimageToHomKernelRestrict f F h hF x x' hx φ := by
        apply (cancel_mono (kernel.ι (restrictQuotient f F h x x' hx))).1
        simpa [a, preimageSnd, preimageFst, preimageToKernelRestrict, preimageToHomKernelRestrict,
          Category.assoc] using hs
      refine ⟨equalizer.lift a ha, ?_⟩
      simp [kernelOfHom_arrow, Category.assoc, a, preimageSnd]


/-- The quotient `Q'_φ = F_{T'}/K'_φ` associated to `φ`.
 The quotient by the equalizer subsheaf is quasi-coherent and relatively flat. -/
theorem pointOfHom_properties (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    (cokernel (@Subobject.mk _ _ _ _ (kernelOfHom_arrow f F h hF x x' hx φ)
        (mono_kernelOfHom_arrow f F h hF x x' hx φ)).arrow).IsQuasicoherent ∧
      Modules.flatOver (cokernel (@Subobject.mk _ _ _ _ (kernelOfHom_arrow f F h hF x x' hx φ)
        (mono_kernelOfHom_arrow f F h hF x x' hx φ)).arrow) (pullback.snd f σ'.hom) := sorry

/-- The quotient of the ambient fibre by the equalizer-defined subsheaf associated to a homomorphism. -/
def pointOfHom (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) : Point f F σ' :=
  Point.ofKernel f F σ' (@Subobject.mk _ _ _ _ (kernelOfHom_arrow f F h hF x x' hx φ)
        (mono_kernelOfHom_arrow f F h hF x x' hx φ)) (pointOfHom_properties f F h hF x x' hx φ).1 (pointOfHom_properties f F h hF x x' hx φ).2

/-- `pointOfHom` is the cokernel of `K'_φ ⊂ F_{T'}`. -/
theorem pointOfHom_spec (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    (pointOfHom f F h hF x x' hx φ).module =
        cokernel (@Subobject.mk _ _ _ _ (kernelOfHom_arrow f F h hF x x' hx φ)
        (mono_kernelOfHom_arrow f F h hF x x' hx φ)).arrow ∧
      (pointOfHom f F h hF x x' hx φ).map =
        cokernel.π (@Subobject.mk _ _ _ _ (kernelOfHom_arrow f F h hF x x' hx φ)
        (mono_kernelOfHom_arrow f F h hF x x' hx φ)).arrow :=
  ⟨rfl, rfl⟩

/-- The constructed quotient `Q'_φ` pulls back to the original quotient point. -/
theorem pointOfHom_rel (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    Rel ((pointOfHom f F h hF x x' hx φ).pullback h) x :=
  sorry

/-- A kernel-identified lift of a quotient point `x` along `T ⊂ T'`. -/
structure Lift (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ) where
  /-- The kernel-identified quotient class on `T'`. -/
  val : (functor f F).obj (op σ')
  /-- The class pulls back to `x` along `T ⊂ T'`. -/
  map_eq :
    (functor f F).map (op h) val = Quotient.mk (quotientSetoid f F σ) x

namespace Lift

/-- Assemble a lift from a quotient point of `F_{T'}` kernel-identified with `x`.
 The class of a lifted quotient restricts to the original quotient class. -/
theorem mkPoint_map_eq (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ)
    (x' : Point f F σ') (hx : Rel (x'.pullback h) x) :
    (functor f F).map (op h) (Quotient.mk (quotientSetoid f F σ') x') = Quotient.mk (quotientSetoid f F σ) x := by
  exact Quotient.sound hx

/-- The quotient-class lift determined by a kernel-identified quotient point. -/
def mkPoint (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ)
    (x' : Point f F σ') (hx : Rel (x'.pullback h) x) : Lift f F h x where
  val := Quotient.mk (quotientSetoid f F σ') x'
  map_eq := mkPoint_map_eq f F h x x' hx

/-- The lift `Q'_φ` associated to a homomorphism `φ` and a base lift. -/
def ofHom (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) : Lift f F h x :=
  mkPoint f F h x (pointOfHom f F h hF x x' hx φ)
    (pointOfHom_rel f F h hF x x' hx φ)

/-- A representative of a lift class restricts to a kernel-identified quotient. -/
theorem representative_rel (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ)
    (L : Lift f F h x) : Rel ((Quotient.out L.val).pullback h) x := by
  apply @Quotient.exact _ (quotientSetoid f F σ) _ _
  change (functor f F).map (op h)
    (Quotient.mk (quotientSetoid f F σ') (Quotient.out L.val)) = _
  rw [Quotient.out_eq, L.map_eq]

/-- Translate a lift by a homomorphism `φ : K ⟶ Q ⊗_{O_T} J`.
Translation uses the quotient by the modified equalizer kernel. -/
def vadd (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (φ : deformationHom f h x) (L : Lift f F h x) : Lift f F h x :=
  ofHom f F h hF x (Quotient.out L.val) (representative_rel f F h x L) φ

/-- The kernel of a second lift maps into the kernel of `Q' ⟶ i_* Q` of a first lift.
 The comparison between two lifted kernels vanishes after quotient restriction. -/
theorem vsubToKernel_zero (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f) (x : Point f F σ)
    (x₁ x₂ : Point f F σ') (hx₁ : Rel (x₁.pullback h) x)
    (hx₂ : Rel (x₂.pullback h) x) :
    (kernel.ι x₁.map ≫ x₂.map) ≫ restrictQuotient f F h x x₂ hx₂ = 0 := by
  rw [Category.assoc, restrictQuotient_comm, ← Category.assoc]
  exact kernelRestrict_comp f F h x x₁ hx₁

/-- The canonical map from one lifted kernel to the restriction kernel of a second quotient. -/
def vsubToKernel (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f) (x : Point f F σ)
    (x₁ x₂ : Point f F σ') (hx₁ : Rel (x₁.pullback h) x)
    (hx₂ : Rel (x₂.pullback h) x) :
    kernel x₁.map ⟶ kernel (restrictQuotient f F h x x₂ hx₂) :=
  kernel.lift (restrictQuotient f F h x x₂ hx₂) (kernel.ι x₁.map ≫ x₂.map) (vsubToKernel_zero f F h hF x x₁ x₂ hx₁ hx₂)

end Lift

/-- The left-column cokernel comparison `coker(i_*(K ⊗ J) ⟶ K') ⟶ i_* K`, as
`cokernel.desc` of `kernelToPushforwardKernel`.
 The kernel column maps compose to zero. -/
theorem kernelColumnCokernelToPushforward_zero (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernelRestrictArrow f F h hF x x' hx ≫ kernelToPushforwardKernel f F h x x' hx = 0 := by
  exact (kernelColumnSequence f F h hF x x' hx).zero

/-- The canonical cokernel comparison from a lifted kernel to the pushed-forward original kernel. -/
def kernelColumnCokernelToPushforward (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    cokernel (kernelRestrictArrow f F h hF x x' hx) ⟶
      (Modules.pushforward (fiberMap f h)).obj (kernel x.map) :=
  cokernel.desc (kernelRestrictArrow f F h hF x x' hx)
    (kernelToPushforwardKernel f F h x x' hx) (kernelColumnCokernelToPushforward_zero f F h hF x x' hx)

/-- The left-column comparison `coker(i_*(K ⊗ J) ⟶ K') ⟶ i_* K` is an
isomorphism. -/
theorem isIso_kernelColumnCokernelToPushforward (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    IsIso (kernelColumnCokernelToPushforward f F h hF x x' hx) :=
  by
  let C := kernelColumnSequence f F h hF x x' hx
  have hC := kernelColumnSequence_shortExact f F h hF x x' hx
  letI : Epi C.g := hC.epi_g
  letI : Mono (cokernel.desc C.f C.g C.zero) := hC.exact.mono_cokernelDesc
  letI : Epi (cokernel.desc C.f C.g C.zero) :=
    epi_of_epi_fac (cokernel.π_desc C.f C.g C.zero)
  change IsIso (cokernel.desc C.f C.g C.zero)
  exact isIso_of_mono_of_epi _

/-- The cokernel of `i_*(K ⊗ J) ⟶ K'` identifies with `i_* K`. -/
def kernelColumnCokernelIso (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    cokernel (kernelRestrictArrow f F h hF x x' hx) ≅
      (Modules.pushforward (fiberMap f h)).obj (kernel x.map) :=
  @asIso _ _ _ _ (kernelColumnCokernelToPushforward f F h hF x x' hx) (isIso_kernelColumnCokernelToPushforward f F h hF x x' hx)

/-- The comparison `i_* K ⟶ mixedCanonicalSequence.X₂` of a lift, obtained by
inverting the left-column cokernel iso and composing with
`mixedSplittingSection`. -/
def kernelPushforwardToMixed (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).obj (kernel x.map) ⟶
      (mixedCanonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))).X₂ :=
  (kernelColumnCokernelIso f F h hF x x' hx).inv ≫
    mixedSplittingSection f F h hF x x' hx

/-- A section of `canonicalSequence.g` extracted from a chosen lift, as the
adjunct of `kernelPushforwardToMixed` along the counit isomorphism. -/
def splittingSection (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernel x.map ⟶ (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).X₂ :=
  (@asIso _ _ _ _ ((Modules.pullbackPushforwardAdjunction (fiberMap f h)).counit.app
      (kernel x.map)) (isIso_counit_fiberMap f h (kernel x.map))).inv ≫
    (Modules.pullback (fiberMap f h)).map
      (kernelPushforwardToMixed f F h hF x x' hx)

set_option backward.isDefEq.respectTransparency false in
/-- A splitting of `canonicalSequence` extracted from a chosen lift of `x`.
 The complementary projection determined by a lift has image in the extension kernel. -/
theorem splittingOfLift_zero (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (𝟙 _ - (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g ≫ splittingSection f F h hF x x' hx) ≫ (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g = 0 := by
  let M := mixedCanonicalSequence f F h hF x
    (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF)
    (adjunctComparison := isIso_idealTensor_to_pushforwardTensorIdeal f F h hF
      (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF))
  let C := canonicalSequence f F h hF x
    (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF)
    (adjunctComparison := isIso_idealTensor_to_pushforwardTensorIdeal f F h hF
      (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF))
    (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))
  have hdesc : mixedSplittingSection f F h hF x x' hx ≫ M.g =
      kernelColumnCokernelToPushforward f F h hF x x' hx := by
    apply (cancel_epi (cokernel.π (kernelRestrictArrow f F h hF x x' hx))).1
    simp [mixedSplittingSection, kernelColumnCokernelToPushforward, kernelToMixed,
      M, mixedCanonicalSequence, kernelToPreimage, preimageSequence, Category.assoc]
  have hM : kernelPushforwardToMixed f F h hF x x' hx ≫ M.g = 𝟙 _ := by
    dsimp only [kernelPushforwardToMixed]
    rw [Category.assoc, hdesc]
    exact (kernelColumnCokernelIso f F h hF x x' hx).inv_hom_id
  have hs : splittingSection f F h hF x x' hx ≫ C.g = 𝟙 _ := by
    let P := Modules.pullback (fiberMap f h)
    let e := @asIso _ _ _ _
      ((Modules.pullbackPushforwardAdjunction (fiberMap f h)).counit.app
        (kernel x.map)) (isIso_counit_fiberMap f h (kernel x.map))
    let k := kernelPushforwardToMixed f F h hF x x' hx
    have hPk : P.map k ≫ P.map M.g = 𝟙 _ :=
      (P.map_comp k M.g).symm.trans ((congrArg P.map hM).trans (P.map_id _))
    change (e.inv ≫ P.map k) ≫ (P.map M.g ≫ e.hom) = 𝟙 _
    calc
      (e.inv ≫ P.map k) ≫ (P.map M.g ≫ e.hom) =
          e.inv ≫ ((P.map k ≫ P.map M.g) ≫ e.hom) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun t => e.inv ≫ t) (Category.assoc _ _ _).symm)
      _ = e.inv ≫ (𝟙 _ ≫ e.hom) :=
        congrArg (fun t => e.inv ≫ (t ≫ e.hom)) hPk
      _ = e.inv ≫ e.hom := congrArg (fun t => e.inv ≫ t) (Category.id_comp _)
      _ = 𝟙 _ := e.inv_hom_id
  change (𝟙 _ - C.g ≫ splittingSection f F h hF x x' hx) ≫ C.g = 0
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs]
  exact sub_eq_zero.mpr (Category.comp_id C.g).symm


set_option backward.isDefEq.respectTransparency false in
/-- The retraction and section extracted from a lift satisfy the splitting identities. -/
theorem splittingOfLift_laws (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).f ≫ (@ShortComplex.Exact.lift _ _ _ _ _ (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).exact _
    (𝟙 _ -
      (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g ≫ splittingSection f F h hF x x' hx)
    (splittingOfLift_zero f F h hF x x' hx) (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).mono_f) = 𝟙 _ ∧
    (splittingSection f F h hF x x' hx) ≫ (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g = 𝟙 _ ∧
    (@ShortComplex.Exact.lift _ _ _ _ _ (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).exact _
    (𝟙 _ -
      (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g ≫ splittingSection f F h hF x x' hx)
    (splittingOfLift_zero f F h hF x x' hx) (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).mono_f) ≫ (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).f + (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g ≫ (splittingSection f F h hF x x' hx) = 𝟙 _ := by
  let C := canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))
  have hC := canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))
  let s := splittingSection f F h hF x x' hx
  letI : Epi C.g := hC.epi_g
  letI : Mono C.f := hC.mono_f
  have hz : (𝟙 _ - C.g ≫ s) ≫ C.g = 0 :=
    splittingOfLift_zero f F h hF x x' hx
  have hs : s ≫ C.g = 𝟙 _ := by
    apply (cancel_epi C.g).1
    have hz' : C.g - C.g ≫ s ≫ C.g = 0 := by
      simpa only [Preadditive.sub_comp, Category.id_comp, Category.assoc] using hz
    change C.g ≫ (s ≫ C.g) = C.g ≫ 𝟙 C.X₃
    rw [Category.comp_id]
    exact (sub_eq_zero.mp hz').symm
  let spl := ShortComplex.Splitting.ofExactOfSection C hC.exact s hs hC.mono_f
  exact ⟨spl.f_r, hs, spl.id⟩

/-- The extension splitting extracted from a lifted quotient using the specified comparison inverses. -/
def splittingOfLift (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).Splitting where
  r := @ShortComplex.Exact.lift _ _ _ _ _ (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).exact _
    (𝟙 _ -
      (canonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).g ≫ splittingSection f F h hF x x' hx)
    (splittingOfLift_zero f F h hF x x' hx) (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))).mono_f
  s := splittingSection f F h hF x x' hx
  f_r := (splittingOfLift_laws f F h hF x x' hx).1
  s_g := (splittingOfLift_laws f F h hF x x' hx).2.1
  id := (splittingOfLift_laws f F h hF x x' hx).2.2

/-- Subtract two kernel-identified lifts, as a homomorphism `K ⟶ Q ⊗_{O_T} J`.
The difference is obtained from the splittings of the canonical obstruction sequence. -/
def Lift.vsub (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)

    (L₁ L₂ : Lift f F h x) : deformationHom f h x :=
  ShortComplex.Splitting.vsub (canonicalSequence_shortExact f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))
      (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module)))
    (splittingOfLift f F h hF x (Quotient.out L₁.val) (Lift.representative_rel f F h x L₁))
    (splittingOfLift f F h hF x (Quotient.out L₂.val) (Lift.representative_rel f F h x L₂))

set_option backward.isDefEq.respectTransparency false in
/-- The splitting difference telescopes through any intermediate lift. -/
theorem Lift.vsub_add_vsub (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f) (x : Point f F σ) (L M N : Lift f F h x) :
    Lift.vsub f F h hF x L M + Lift.vsub f F h hF x M N =
      Lift.vsub f F h hF x L N := by
  let C := canonicalSequence f F h hF x
    (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF)
    (adjunctComparison := isIso_idealTensor_to_pushforwardTensorIdeal f F h hF
      (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF))
    (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))
  have hC := canonicalSequence_shortExact f F h hF x
    (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF)
    (adjunctComparison := isIso_idealTensor_to_pushforwardTensorIdeal f F h hF
      (tensorComparison := isIso_tensorIdeal_comparison_fiberF f F h hF))
    (counitComparison := isIso_counit_fiberMap f h (tensorIdeal f h x.module))
  let s (L : Lift f F h x) : C.Splitting :=
    splittingOfLift f F h hF x (Quotient.out L.val) (Lift.representative_rel f F h x L)
  letI : Mono C.f := hC.mono_f
  apply (cancel_mono C.f).1
  change (ShortComplex.Splitting.vsub hC (s L) (s M) +
      ShortComplex.Splitting.vsub hC (s M) (s N)) ≫ C.f =
    ShortComplex.Splitting.vsub hC (s L) (s N) ≫ C.f
  calc
    _ = ShortComplex.Splitting.vsub hC (s L) (s M) ≫ C.f +
        ShortComplex.Splitting.vsub hC (s M) (s N) ≫ C.f :=
      Preadditive.add_comp _ _ _ _ _ _
    _ = ((s L).s - (s M).s) + ((s M).s - (s N).s) :=
      congrArg₂ (· + ·) (ShortComplex.Splitting.vsub_f hC (s L) (s M))
        (ShortComplex.Splitting.vsub_f hC (s M) (s N))
    _ = (s L).s - (s N).s := sub_add_sub_cancel _ _ _
    _ = _ := (ShortComplex.Splitting.vsub_f hC (s L) (s N)).symm

/-- A lift has zero splitting difference from itself. -/
theorem Lift.vsub_self (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f) (x : Point f F σ) (L : Lift f F h x) :
    Lift.vsub f F h hF x L L = 0 := by
  have hsum := Lift.vsub_add_vsub f F h hF x L L L
  exact (add_left_cancel (hsum.trans (add_zero _).symm))

/-- The difference `L₁ -ᵥ L₂` is the unique `φ` whose associated functor class
`Q'_φ` equals `L₁` relative to `L₂`. -/
theorem Lift.vsub_spec (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)



    (L₁ L₂ : Lift f F h x) (φ : deformationHom f h x) :
    Lift.vsub f F h hF x L₁ L₂ = φ ↔
      L₁ = Lift.vadd f F h hF x φ L₂ :=
  sorry

/-- Translation laws follow from the characterization by splitting difference. -/
theorem Lift.vadd_laws (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f) (x : Point f F σ) :
    (∀ L, Lift.vadd f F h hF x 0 L = L) ∧
    (∀ φ ψ L, Lift.vadd f F h hF x (φ + ψ) L =
      Lift.vadd f F h hF x φ (Lift.vadd f F h hF x ψ L)) ∧
    (∀ L M, Lift.vadd f F h hF x (Lift.vsub f F h hF x L M) M = L) ∧
    (∀ φ L, Lift.vsub f F h hF x (Lift.vadd f F h hF x φ L) L = φ) := by
  have htranslate (φ) (L : Lift f F h x) :
      Lift.vsub f F h hF x (Lift.vadd f F h hF x φ L) L = φ :=
    (Lift.vsub_spec f F h hF x _ L φ).2 rfl
  refine ⟨?_, ?_, ?_, htranslate⟩
  · intro L
    exact ((Lift.vsub_spec f F h hF x L L 0).1
      (Lift.vsub_self f F h hF x L)).symm
  · intro φ ψ L
    apply Eq.symm
    apply (Lift.vsub_spec f F h hF x _ L (φ + ψ)).1
    rw [← Lift.vsub_add_vsub f F h hF x _ (Lift.vadd f F h hF x ψ L) L,
      htranslate, htranslate]
  · intro L M
    exact ((Lift.vsub_spec f F h hF x L M _).1 rfl).symm

/-- Assume `F`
is flat over `B` and `T ⊂ T'` is a first-order thickening of schemes over `B`.
If `o_x(T') = 0`, then the set of kernel-identified lifts `x' ∈ Q_{F/X/B}(T')`
is a principal homogeneous space under `Hom_{O_{X_T}}(K, Q ⊗_{O_T} J)`. -/
@[stacks 0CZV]
theorem lifts_addTorsor (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    [HasExt.{u} (fiber f σ).Modules]
    (x : Point f F σ)
    (hobs : obstruction f F h hF x = 0) :
    ∃ t : AddTorsor (deformationHom f h x) (Lift f F h x),
      t.toVAdd.vadd = Lift.vadd f F h hF x ∧
        t.toVSub.vsub = Lift.vsub f F h hF x := by
  obtain ⟨x', hx⟩ := (obstruction_eq_zero_iff f F h hF x).1 hobs
  letI : Nonempty (Lift f F h x) := ⟨Lift.mkPoint f F h x x' hx⟩
  refine ⟨{
    vadd := Lift.vadd f F h hF x
    vsub := Lift.vsub f F h hF x
    zero_vadd := (Lift.vadd_laws f F h hF x).1
    add_vadd := (Lift.vadd_laws f F h hF x).2.1
    vsub_vadd' := (Lift.vadd_laws f F h hF x).2.2.1
    vadd_vsub' := (Lift.vadd_laws f F h hF x).2.2.2 }, rfl, rfl⟩

/-- Given a lift of `x` to `Q_{F/X/B}(T')`, the assignment `φ ↦ Q'_φ` is a
bijection between `Hom_{O_{X_T}}(K, Q ⊗_{O_T} J)` and the set of
kernel-identified lifts of `x`. -/
theorem pointOfHom_bijective (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    Function.Bijective (fun φ : deformationHom f h x ↦
      Lift.ofHom f F h hF x x' hx φ) :=
  sorry

/-- The Hom-group `Hom_{O_{X_T}}(K, Q ⊗_{O_T} J)` acts simply transitively on
the nonempty type of kernel-identified lifts. The flatness witness is an explicit parameter.
 Translation and difference of quotient lifts satisfy the torsor identities. -/
theorem addTorsorLift_laws (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)



    [Nonempty (Lift f F h x)] :
    (∀ L, Lift.vadd f F h hF x 0 L = L) ∧
    (∀ φ ψ L, Lift.vadd f F h hF x (φ + ψ) L = Lift.vadd f F h hF x φ (Lift.vadd f F h hF x ψ L)) ∧
    (∀ L M, Lift.vadd f F h hF x (Lift.vsub f F h hF x L M) M = L) ∧
    (∀ φ L, Lift.vsub f F h hF x (Lift.vadd f F h hF x φ L) L = φ) :=
  Lift.vadd_laws f F h hF x

/-- The torsor of quotient lifts with its concrete translation and difference operations. -/
@[reducible] def addTorsorLift (f : X ⟶ B) (F : X.Modules) [F.IsQuasicoherent]
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)



    [Nonempty (Lift f F h x)] :
    AddTorsor (deformationHom f h x) (Lift f F h x) where
  vadd := Lift.vadd f F h hF x
  vsub := Lift.vsub f F h hF x
  zero_vadd := (addTorsorLift_laws f F h hF x).1
  add_vadd := (addTorsorLift_laws f F h hF x).2.1
  vsub_vadd' := (addTorsorLift_laws f F h hF x).2.2.1
  vadd_vsub' := (addTorsorLift_laws f F h hF x).2.2.2

end AlgebraicGeometry.AlgebraicSpace.Quot
