module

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

/-- The group `Hom_{O_{X_T}}(K, Q ⊗_{O_T} J)` acting on first-order lifts. -/
abbrev deformationHom (f : X ⟶ B) {F : X.Modules} {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) :=
  kernel x.map ⟶ tensorIdeal f h x.module

/-- `deformationHom` is the Hom-group from the kernel of the quotient to
`Q ⊗_{O_T} J`. -/
theorem deformationHom_eq (f : X ⟶ B) {F : X.Modules} {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) :
    deformationHom f h x = (kernel x.map ⟶ tensorIdeal f h x.module) :=
  sorry

/-- The quotient morphism of a quotient point is an epimorphism. -/
theorem epi_point_map {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    (x : Point f F σ) : Epi x.map :=
  x.map_epi

/-- Kernel inclusions of kernel-identified quotient points commute with the
subobject identification. -/
theorem relIso_kernel_comm {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    {x₁ x₂ : Point f F σ} (hx : Rel x₁ x₂) :
    kernel.ι x₁.map ≫ (Iso.refl (fiberF f F σ)).hom =
      ((kernelSubobjectIso x₁.map).symm ≪≫
          Subobject.isoOfEq (kernelSubobject x₁.map) (kernelSubobject x₂.map) hx ≪≫
            kernelSubobjectIso x₂.map).hom ≫
        kernel.ι x₂.map := by
  simp [Iso.trans_hom, Category.assoc, Subobject.isoOfEq_hom]

/-- The isomorphism of targets over `F_T` supplied by kernel identification. -/
def relIso {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    {x₁ x₂ : Point f F σ} (hx : Rel x₁ x₂) : x₁.module ≅ x₂.module :=
  Point.relIso hx

/-- The isomorphism of targets commutes with the quotient maps from `F_T`. -/
theorem relIso_hom_comp {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    {x₁ x₂ : Point f F σ} (hx : Rel x₁ x₂) :
    x₁.map ≫ (relIso hx).hom = x₂.map :=
  Point.relIso_hom_comp hx

/-- The restriction `Q' ⟶ i_* Q` of a lift along `T ⊂ T'`. -/
def restrictQuotient (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    x'.module ⟶ (Modules.pushforward (fiberMap f h)).obj x.module :=
  (Modules.pullbackPushforwardAdjunction (fiberMap f h)).unit.app x'.module ≫
    (Modules.pushforward (fiberMap f h)).map (relIso hx).hom

/-- `restrictQuotient` is the adjunction unit followed by `i_*` of `relIso`. -/
theorem restrictQuotient_eq (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    restrictQuotient f F h x x' hx =
      (Modules.pullbackPushforwardAdjunction (fiberMap f h)).unit.app x'.module ≫
        (Modules.pushforward (fiberMap f h)).map (relIso hx).hom :=
  sorry

/-- The square comparing the quotient maps of a lift with `restrictQuotient`. -/
theorem restrictQuotient_comm (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    x'.map ≫ restrictQuotient f F h x x' hx =
      unitToPushforward f F h ≫
        (Modules.pushforward (fiberMap f h)).map x.map :=
  sorry

/-- The vanishing needed to lift `unitInclusion ≫ x'.map` through
`restrictQuotient`. -/
theorem unitInclusion_comp_restrictQuotient (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))) ≫ x'.map ≫ restrictQuotient f F h x x' hx = 0 :=
  sorry

/-- The map `i_*(F_T ⊗_{O_T} J) ⟶ ker(Q' ⟶ i_* Q)` from the 3×3. -/
def fiberTensorToKernelRestrict (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h (fiberF f F σ)) ⟶
      kernel (restrictQuotient f F h x x' hx) :=
  kernel.lift (restrictQuotient f F h x x' hx)
    ((unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))) ≫ x'.map)
    (unitInclusion_comp_restrictQuotient f F h hF x x' hx)

/-- `fiberTensorToKernelRestrict` is the kernel lift of `unitInclusion ≫ x'.map`. -/
theorem fiberTensorToKernelRestrict_eq (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    fiberTensorToKernelRestrict f F h hF x x' hx =
      kernel.lift (restrictQuotient f F h x x' hx)
        ((unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))) ≫ x'.map)
        (unitInclusion_comp_restrictQuotient f F h hF x x' hx) :=
  sorry

/-- The top row of the 3×3, pushed forward to `X_{T'}`.
 The specified column maps compose to zero and form a short exact sequence. -/
theorem tensorKernelPushforwardSequence_laws (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left] (x : Point f F σ) :
    ∃ hz : ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map))) ≫ ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map)) = 0,
      (ShortComplex.mk ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map))) ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map)) hz).ShortExact := sorry

/-- The tensor-kernel short complex pushed forward along a first-order thickening. -/
def tensorKernelPushforwardSequence (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left] (x : Point f F σ) :
    ShortComplex (fiber f σ').Modules where
  X₁ := (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h (kernel x.map))
  X₂ := (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h (fiberF f F σ))
  X₃ := (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h x.module)
  f := (Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map))
  g := (Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map)
  zero := by
    rw [← Functor.map_comp, tensorKernelSequence_zero, Functor.map_zero]

/-- Pushing the tensor-kernel sequence along a first-order thickening preserves short exactness. -/
theorem tensorKernelPushforwardSequence_shortExact (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left] (x : Point f F σ) :
    (tensorKernelPushforwardSequence f F h x).ShortExact :=
  (tensorKernelPushforwardSequence_laws f F h x).choose_spec

/-- The vanishing of `unitInclusion ≫ x'.map` on `i_*(K ⊗ J)`. -/
theorem tensorKernel_comp_unitInclusion_map (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)) ≫
      (unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))) ≫ x'.map = 0 :=
  sorry

/-- The cokernel of `i_*(K ⊗ J ⟶ F_T ⊗ J)`, used as the honest domain of the
right-column arrow of a lift. -/
abbrev tensorIdealPushforwardCokernel (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ) : (fiber f σ').Modules :=
  cokernel
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)))

/-- The right-column arrow of a lift, as `cokernel.desc` of `unitInclusion ≫ x'.map`
along `i_*(K ⊗ J ⟶ F_T ⊗ J)`. -/
def tensorIdealToQuotient (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    tensorIdealPushforwardCokernel f F h x ⟶ x'.module :=
  cokernel.desc
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)))
    ((unitInclusion f F h hF
      (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))
      (adjunctComparison := (isIso_idealTensor_to_pushforwardTensorIdeal f F h hF (tensorComparison := (isIso_tensorIdeal_comparison_fiberF f F h hF))))) ≫ x'.map)
    (tensorKernel_comp_unitInclusion_map f F h hF x x' hx)

/-- The cokernel comparison `coker(K ⊗ J ⟶ F_T ⊗ J) ⟶ Q ⊗_{O_T} J`. -/
def tensorIdealCokernelDesc (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) :
    cokernel (tensorIdeal_map f h (kernel.ι x.map)) ⟶ tensorIdeal f h x.module :=
  cokernel.desc (tensorIdeal_map f h (kernel.ι x.map))
    (tensorIdeal_map f h x.map) (tensorKernelSequence_zero f F h x)

/-- The cokernel comparison `coker(K ⊗ J ⟶ F_T ⊗ J) ⟶ Q ⊗_{O_T} J` is an
isomorphism. -/
theorem isIso_tensorIdealCokernelDesc (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ) :
    IsIso (tensorIdealCokernelDesc f F h x) :=
  sorry

/-- The cokernel of `K ⊗ J ⟶ F_T ⊗ J` identifies with `Q ⊗_{O_T} J`. -/
def tensorIdealCokernelIso (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') (x : Point f F σ) :
    cokernel (tensorIdeal_map f h (kernel.ι x.map)) ≅ tensorIdeal f h x.module :=
  @asIso _ _ _ _ (tensorIdealCokernelDesc f F h x) (isIso_tensorIdealCokernelDesc f F h x)

/-- The identification `coker(K ⊗ J ⟶ F_T ⊗ J) ≅ Q ⊗ J` sends the cokernel
projection to `F_T ⊗ J ⟶ Q ⊗ J`. -/
theorem tensorIdealCokernelIso_hom (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ) :
    cokernel.π (tensorIdeal_map f h (kernel.ι x.map)) ≫
      (tensorIdealCokernelIso f F h x).hom =
    tensorIdeal_map f h x.map :=
  sorry

/-- The cokernel comparison `coker(i_*(K ⊗ J ⟶ F_T ⊗ J)) ⟶ i_*(Q ⊗_{O_T} J)`. -/
def tensorIdealPushforwardCokernelDesc (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') (x : Point f F σ) :
    tensorIdealPushforwardCokernel f F h x ⟶
      (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h x.module) :=
  cokernel.desc
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map)))
    ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map))
    (by rw [← Functor.map_comp, tensorKernelSequence_zero, Functor.map_zero])

/-- The cokernel comparison `coker(i_*(K ⊗ J ⟶ F_T ⊗ J)) ⟶ i_*(Q ⊗_{O_T} J)` is
an isomorphism. -/
theorem isIso_tensorIdealPushforwardCokernelDesc (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left] (x : Point f F σ) :
    IsIso (tensorIdealPushforwardCokernelDesc f F h x) :=
  sorry

/-- The cokernel of `i_*(K ⊗ J ⟶ F_T ⊗ J)` identifies with `i_*(Q ⊗_{O_T} J)`. -/
def tensorIdealPushforwardCokernelIso (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left] (x : Point f F σ) :
    tensorIdealPushforwardCokernel f F h x ≅
      (Modules.pushforward (fiberMap f h)).obj (tensorIdeal f h x.module) :=
  @asIso _ _ _ _ (tensorIdealPushforwardCokernelDesc f F h x) (isIso_tensorIdealPushforwardCokernelDesc f F h x)

/-- The identification `coker(i_*(K ⊗ J ⟶ F_T ⊗ J)) ≅ i_*(Q ⊗ J)` sends the
cokernel projection to `i_*(F_T ⊗ J ⟶ Q ⊗ J)`. -/
theorem tensorIdealPushforwardCokernelIso_hom (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left] (x : Point f F σ) :
    cokernel.π
        ((Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h (kernel.ι x.map))) ≫
      (tensorIdealPushforwardCokernelIso f F h x).hom =
    (Modules.pushforward (fiberMap f h)).map (tensorIdeal_map f h x.map) :=
  sorry

/-- The right column `0 ⟶ coker(i_*(K ⊗ J ⟶ F_T ⊗ J)) ⟶ Q' ⟶ i_* Q ⟶ 0` of a
lift.
 The specified column maps compose to zero and form a short exact sequence. -/
theorem quotientColumnSequence_laws (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    ∃ hz : (tensorIdealToQuotient f F h hF x x' hx) ≫ (restrictQuotient f F h x x' hx) = 0,
      (ShortComplex.mk (tensorIdealToQuotient f F h hF x x' hx) (restrictQuotient f F h x x' hx) hz).ShortExact := sorry

/-- The quotient column of a lifted flat quotient, with its canonical cokernel inclusion. -/
def quotientColumnSequence (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    ShortComplex (fiber f σ').Modules where
  X₁ := tensorIdealPushforwardCokernel f F h x
  X₂ := x'.module
  X₃ := (Modules.pushforward (fiberMap f h)).obj x.module
  f := tensorIdealToQuotient f F h hF x x' hx
  g := restrictQuotient f F h x x' hx
  zero := (quotientColumnSequence_laws f F h hF x x' hx).choose

/-- The canonical sequence from the ideal tensor quotient to a lifted quotient and its reduction is short exact. -/
theorem quotientColumnSequence_shortExact (f : X ⟶ B) (F : X.Modules) {σ σ' : SchemeOver B}
    (h : σ ⟶ σ') [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ) (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    (quotientColumnSequence f F h hF x x' hx).ShortExact :=
  (quotientColumnSequence_laws f F h hF x x' hx).choose_spec

/-- The adjunct `F_T ⊗_{O_T} J ⟶ i^*(ker(Q' ⟶ i_* Q))` of
`fiberTensorToKernelRestrict`. -/
def fiberTensorToPullbackKernel (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    tensorIdeal f h (fiberF f F σ) ⟶
      (Modules.pullback (fiberMap f h)).obj
        (kernel (restrictQuotient f F h x x' hx)) :=
  (@asIso _ _ _ _ ((Modules.pullbackPushforwardAdjunction (fiberMap f h)).counit.app
      (tensorIdeal f h (fiberF f F σ))) (isIso_counit_fiberMap f h (tensorIdeal f h (fiberF f F σ)))).inv ≫
    (Modules.pullback (fiberMap f h)).map
      (fiberTensorToKernelRestrict f F h hF x x' hx)

/-- The vanishing of `fiberTensorToPullbackKernel` on `K ⊗_{O_T} J`. -/
theorem tensorKernel_comp_fiberTensorToPullbackKernel (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    tensorIdeal_map f h (kernel.ι x.map) ≫
        fiberTensorToPullbackKernel f F h hF x x' hx = 0 :=
  sorry

/-- The comparison `coker(K ⊗ J ⟶ F_T ⊗ J) ⟶ i^*(ker(Q' ⟶ i_* Q))` of the
right column, as `cokernel.desc` of `fiberTensorToPullbackKernel`. -/
def tensorIdealToPullbackKernel (f : X ⟶ B) (F : X.Modules)
    {σ σ' : SchemeOver B} (h : σ ⟶ σ')
    [AlgebraicGeometry.IsFirstOrderThickening h.left.left]
    (hF : Modules.flatOver F f)
    (x : Point f F σ)
    (x' : Point f F σ')
    (hx : Rel (x'.pullback h) x) :
    cokernel (tensorIdeal_map f h (kernel.ι x.map)) ⟶
      (Modules.pullback (fiberMap f h)).obj
        (kernel (restrictQuotient f F h x x' hx)) :=
  cokernel.desc (tensorIdeal_map f h (kernel.ι x.map))
    (fiberTensorToPullbackKernel f F h hF x x' hx)
    (tensorKernel_comp_fiberTensorToPullbackKernel f F h hF x x' hx)

end AlgebraicGeometry.AlgebraicSpace.Quot
