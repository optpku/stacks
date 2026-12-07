module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Deformation.QuotientColumn

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Obstruction
public import ReasLib.Algebra.Homology.ShortComplex.Splitting

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/- The kernel of a lift maps into `i_* F_T` with vanishing composite along `i_* x.map`. -/
theorem kernelRestrict_comp (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (kernel.ι x'.map ≫ unitToPushforward f F h) ≫
        (Modules.pushforward (fiberMap f h)).map x.map = 0 :=
  sorry

/-- The restriction `K' ⟶ ker(i_* (F_T ⟶ Q))` of the kernel of a lift. -/
def kernelRestrict (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernel x'.map ⟶
      kernel ((Modules.pushforward (fiberMap f h)).map x.map) :=
  kernel.lift ((Modules.pushforward (fiberMap f h)).map x.map)
    (kernel.ι x'.map ≫ unitToPushforward f F h) (kernelRestrict_comp f F h x x' hx)

/-- The vanishing of `i_*(K ⊗ J) ⟶ F_{T'} ⟶ Q'` needed to define `K ⊗ J ⟶ K'`. -/
theorem kernelRestrictArrow_comp (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)) ≫
      (unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF)))))) ≫ x'.map = 0 :=
  sorry

/-- The left vertical arrow `i_*(K ⊗ J) ⟶ K'` of the 3×3 diagram of a lift. -/
def kernelRestrictArrow (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h (kernel x.map)) ⟶
      kernel x'.map :=
  kernel.lift x'.map
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)) ≫
      (unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))))
    (kernelRestrictArrow_comp f F h hF x x' hx)

/-- The vanishing of `i^*(K' ⟶ i_* F_T)` after `x.map`. -/
theorem pullbackKernel_comp_map (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    ((Modules.pullback (fiberMap f h)).map
        (kernel.ι x'.map ≫ unitToPushforward f F h) ≫
      (Modules.pullbackPushforwardAdjunction (fiberMap f h)).counit.app
        (fiberF f F σ)) ≫ x.map = 0 :=
  sorry

/-- The left-column projection `i^* K' ⟶ K` of a lift. -/
def pullbackKernelRestrict (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pullback (fiberMap f h)).obj (kernel x'.map) ⟶ kernel x.map :=
  kernel.lift x.map
    ((Modules.pullback (fiberMap f h)).map
        (kernel.ι x'.map ≫ unitToPushforward f F h) ≫
      (Modules.pullbackPushforwardAdjunction (fiberMap f h)).counit.app
        (fiberF f F σ))
    (pullbackKernel_comp_map f F h x x' hx)

/-- The left-column projection `K' ⟶ i_* K` of a lift. -/
def kernelToPushforwardKernel (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernel x'.map ⟶
      (Modules.pushforward (fiberMap f h)).obj (kernel x.map) :=
  (Modules.pullbackPushforwardAdjunction (fiberMap f h)).unit.app (kernel x'.map) ≫
    (Modules.pushforward (fiberMap f h)).map
      (pullbackKernelRestrict f F h x x' hx)

/-- The left column `0 ⟶ i_*(K ⊗ J) ⟶ K' ⟶ i_* K ⟶ 0` of a lift.
 The specified column maps compose to zero and form a short exact sequence. -/
theorem kernelColumnSequence_laws (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    ∃ hz : (kernelRestrictArrow f F h hF x x' hx) ≫ (kernelToPushforwardKernel f F h x x' hx) = 0,
      (ShortComplex.mk (kernelRestrictArrow f F h hF x x' hx) (kernelToPushforwardKernel f F h x x' hx) hz).ShortExact := sorry

/-- The kernel column of a lifted flat quotient. -/
def kernelColumnSequence (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    ShortComplex (fiber f σ').Modules where
  X₁ := (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h (kernel x.map))
  X₂ := kernel x'.map
  X₃ := (Modules.pushforward (fiberMap f h)).obj (kernel x.map)
  f := kernelRestrictArrow f F h hF x x' hx
  g := kernelToPushforwardKernel f F h x x' hx
  zero := (kernelColumnSequence_laws f F h hF x x' hx).choose

/-- The canonical sequence from the ideal tensor kernel to a lifted kernel and its reduction is short exact. -/
theorem kernelColumnSequence_shortExact (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (kernelColumnSequence f F h hF x x' hx).ShortExact :=
  (kernelColumnSequence_laws f F h hF x x' hx).choose_spec

/-- The preimage `π⁻¹(K) ⊂ F_{T'}` is the middle object of `preimageSequence`. -/
abbrev preimageModule (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) : (fiber f σ').Modules :=
  (preimageSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))).X₂

/-- The first projection of `π⁻¹(K)` lands in `i_* K`. -/
abbrev preimageFst (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) :
    preimageModule f F h hF x ⟶
      (Modules.pushforward (fiberMap f h)).obj (kernel x.map) :=
  @Limits.pullback.fst (fiber f σ').Modules _ _ _ _
    ((Modules.pushforward (fiberMap f h)).map (kernel.ι x.map))
    (unitToPushforward f F h)
    (HasLimitsOfShape.has_limit (C := (fiber f σ').Modules) _)

/-- The second projection of `π⁻¹(K)` lands in `F_{T'}`. -/
abbrev preimageSnd (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) :
    preimageModule f F h hF x ⟶ fiberF f F σ' :=
  @Limits.pullback.snd (fiber f σ').Modules _ _ _ _
    ((Modules.pushforward (fiberMap f h)).map (kernel.ι x.map))
    (unitToPushforward f F h)
    (HasLimitsOfShape.has_limit (C := (fiber f σ').Modules) _)

/-- Compatibility of `kernelToPushforwardKernel` with the pullback defining `π⁻¹(K)`. -/
theorem kernelToPreimage_condition (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f) (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernelToPushforwardKernel f F h x x' hx ≫
        (Modules.pushforward (fiberMap f h)).map (kernel.ι x.map) =
      kernel.ι x'.map ≫ unitToPushforward f F h :=
  sorry

/-- The map `K' ⟶ π⁻¹(K)` of a lift. -/
def kernelToPreimage (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernel x'.map ⟶ preimageModule f F h hF x :=
  @Limits.pullback.lift (fiber f σ').Modules _ _ _ _ _
    ((Modules.pushforward (fiberMap f h)).map (kernel.ι x.map))
    (unitToPushforward f F h)
    (HasLimitsOfShape.has_limit (C := (fiber f σ').Modules) _)
    (kernelToPushforwardKernel f F h x x' hx)
    (kernel.ι x'.map)
    (kernelToPreimage_condition f F h hF x x' hx)

/-- The map `K' ⟶ mixedCanonicalSequence.X₂` of a lift. -/
def kernelToMixed (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernel x'.map ⟶ (mixedCanonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))).X₂ :=
  kernelToPreimage f F h hF x x' hx ≫
    Limits.pushout.inr
      ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map))
      (preimageSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))).f

/-- `K ⊗ J` is killed in `mixedCanonicalSequence.X₂` along a lift. -/
theorem kernelRestrictArrow_comp_kernelToMixed (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    kernelRestrictArrow f F h hF x x' hx ≫ kernelToMixed f F h hF x x' hx = 0 :=
  sorry

/-- A section of `mixedCanonicalSequence.X₂` extracted from a lift, as
`cokernel.desc` of `kernelToMixed` along `kernelRestrictArrow`. -/
def mixedSplittingSection (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    cokernel (kernelRestrictArrow f F h hF x x' hx) ⟶
      (mixedCanonicalSequence f F h hF x
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))).X₂ :=
  cokernel.desc (kernelRestrictArrow f F h hF x x' hx)
    (kernelToMixed f F h hF x x' hx)
    (kernelRestrictArrow_comp_kernelToMixed f F h hF x x' hx)

/-- The vanishing of `preimageSnd ≫ x'.map` after `restrictQuotient`. -/
theorem preimageSnd_comp_restrictQuotient (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    preimageSnd f F h hF x ≫ x'.map ≫ restrictQuotient f F h x x' hx = 0 :=
  sorry

/-- The map `π⁻¹(K) ⟶ ker(Q' ⟶ i_* Q)` recording the image in `Q'`. -/
def preimageToKernelRestrict (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    preimageModule f F h hF x ⟶ kernel (restrictQuotient f F h x x' hx) :=
  kernel.lift (restrictQuotient f F h x x' hx)
    (preimageSnd f F h hF x ≫ x'.map)
    (preimageSnd_comp_restrictQuotient f F h hF x x' hx)

/-- The vanishing of `i_*(K ⊗ J ⟶ F_T ⊗ J)` on `fiberTensorToKernelRestrict`. -/
theorem tensorKernel_comp_fiberTensorToKernelRestrict (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)) ≫
      fiberTensorToKernelRestrict f F h hF x x' hx = 0 :=
  sorry

/-- The comparison `coker(i_*(K ⊗ J ⟶ F_T ⊗ J)) ⟶ ker(Q' ⟶ i_* Q)`. -/
def tensorIdealPushforwardCokernelToKernelRestrict (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    tensorIdealPushforwardCokernel f F h x ⟶
      kernel (restrictQuotient f F h x x' hx) :=
  cokernel.desc
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)))
    (fiberTensorToKernelRestrict f F h hF x x' hx)
    (tensorKernel_comp_fiberTensorToKernelRestrict f F h hF x x' hx)

/-- The inclusion `i_*(Q ⊗_{O_T} J) ↪ ker(Q' ⟶ i_* Q)` of the right column. -/
def tensorIdealToKernelRestrict (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h x.module) ⟶
      kernel (restrictQuotient f F h x x' hx) :=
  (tensorIdealPushforwardCokernelIso f F h x).inv ≫
    tensorIdealPushforwardCokernelToKernelRestrict f F h hF x x' hx

/-- The inclusion `i_*(Q ⊗_{O_T} J) ↪ ker(Q' ⟶ i_* Q)` recovers
`fiberTensorToKernelRestrict` after `i_*(F_T ⊗ J ⟶ Q ⊗ J)`. -/
theorem tensorIdealToKernelRestrict_comp (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map) ≫
      tensorIdealToKernelRestrict f F h hF x x' hx =
    fiberTensorToKernelRestrict f F h hF x x' hx :=
  sorry

/-- The comparison `π⁻¹(K) ⟶ ker(Q' ⟶ i_* Q)` sending a local section with
image `k` in `K` to `φ(k)`. -/
def preimageToHomKernelRestrict (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x)
    (φ : deformationHom f h x) :
    preimageModule f F h hF x ⟶ kernel (restrictQuotient f F h x x' hx) :=
  preimageFst f F h hF x ≫
    (Modules.pushforward (fiberMap f h)).map φ ≫
      tensorIdealToKernelRestrict f F h hF x x' hx

end AlgebraicGeometry.AlgebraicSpace.Quot
