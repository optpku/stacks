module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle.ZeroSection
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Geometric base of the punctured-line-bundle de Rham construction

The punctured space, its ambient de Rham complex and stalk conventions are defined
independently of any presentation or homogeneous decomposition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [hℒ : Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [hP : Scheme.IsRelativeSpectrumOver P]

/-- The open complement of the zero section in the total space of a line bundle. -/
def puncturedOpen : (Scheme.associatedVectorBundle ℒ P).Opens :=
  @closedImmersionComplement (Scheme.associatedVectorBundle ℒ P) X
    (@Scheme.AssociatedVectorBundle.zeroSection X (Over.mk (𝟙 X)) ℒ hℒ P hP)
    (@Scheme.AssociatedVectorBundle.zeroSection_isClosedImmersion X
      (Over.mk (𝟙 X)) ℒ hℒ P hP)

/-- The underlying set of the punctured total space is the complement of the image of the
zero section. -/
theorem puncturedOpen_coe :
    (puncturedOpen ℒ P : Set (Scheme.associatedVectorBundle ℒ P)) =
      (Set.range
        (@Scheme.AssociatedVectorBundle.zeroSection X (Over.mk (𝟙 X)) ℒ hℒ P hP).base)ᶜ :=
  rfl

/-- The projection from the punctured total space to the base of the line bundle. -/
noncomputable def puncturedProjection : (puncturedOpen ℒ P).toScheme ⟶ X :=
  (puncturedOpen ℒ P).ι ≫ Scheme.associatedVectorBundleπ ℒ P

/-- The commutative square used to push the relative de Rham complex of the punctured total
space to the base of the line bundle. -/
theorem deRhamSquare :
    CommSq (puncturedProjection ℒ P).toLRSHom.toShHom
      (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom
      f.toLRSHom.toShHom (𝟙 S : S ⟶ S).toLRSHom.toShHom := by
  constructor
  change _ = _ ≫ 𝟙 _
  rw [Category.comp_id]
  rfl

/-- The pushed-forward relative de Rham complex of the punctured total space. -/
noncomputable def pushedForwardDeRham :
    CochainComplex (Modules f.toLRSHom.toShHom) ℤ :=
  ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
      (RingedSpace.DeRham.complex
        (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom)).extend embeddingUpNat

/-- The canonical map from ordinary relative forms to pushed-forward forms on the punctured
total space. -/
noncomputable def ordinaryToPushedForward :
    (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat ⟶
      pushedForwardDeRham f ℒ P :=
  HomologicalComplex.extendMap
    (RingedSpace.DeRham.map (deRhamSquare f ℒ P)) embeddingUpNat

/-- The ordinary relative de Rham complex, extended from nonnegative to integral degrees. -/
noncomputable abbrev ordinaryComplex :
    CochainComplex (Modules f.toLRSHom.toShHom) ℤ :=
  (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat

/-- The stalk functor for modules over the coefficient sheaf of the relative de Rham
complex. -/
noncomputable def stalkFunctor (x : X) :=
  SheafOfModules.stalkFunctorOfCommRing
    (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) x

/-- A section of the stalk of `ℒ` at `x` is a generator when its span is the whole stalk. -/
def IsStalkGenerator (x : X) (s : RingedSpace.stalkModuleCat ℒ x) : Prop :=
  Submodule.span (X.presheaf.stalk x) {s} = ⊤

/-- A specified local section is a frame precisely when its germ generates at every
point of the open. This condition does not choose a trivialization. -/
def IsLocalFrame (U : X.Opens) (s : ℒ.val.obj (Opposite.op U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U),
    IsStalkGenerator ℒ x (TopCat.Presheaf.germ ℒ.val.presheaf U x hx s)

omit hℒ in
/-- A frame restricts to a frame, with no additional trivialization data. -/
theorem IsLocalFrame.restrict {U V : X.Opens} {s : ℒ.val.obj (Opposite.op U)}
    (hs : IsLocalFrame ℒ U s) (h : V ≤ U) :
    IsLocalFrame ℒ V (ℒ.val.map (homOfLE h).op s) := by
  intro x hx
  change IsStalkGenerator ℒ x
    (TopCat.Presheaf.germ ℒ.val.presheaf V x hx
      (ℒ.val.presheaf.map (homOfLE h).op s))
  rw [TopCat.Presheaf.germ_res_apply]
  exact hs x (h hx)

omit hℒ in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a frame by an ordinary unit preserves the generator condition. -/
theorem IsLocalFrame.unit_smul {U : X.Opens} {s : ℒ.val.obj (Opposite.op U)}
    (hs : IsLocalFrame ℒ U s) (g : (X.presheaf.obj (Opposite.op U))ˣ) :
    IsLocalFrame ℒ U (g.val • s) := by
  intro x hx
  change Submodule.span (X.presheaf.stalk x)
    {TopCat.Presheaf.germ ℒ.val.presheaf U x hx (g.val • s)} = ⊤
  rw [PresheafOfModules.germ_smul ℒ.val]
  exact (Submodule.span_singleton_smul_eq
    (g.isUnit.map (X.presheaf.germ U x hx).hom) _).trans (hs x hx)

/-- Evaluation of the shifted ordinary de Rham complex in degree `p` is canonically
evaluation of the ordinary complex in degree `q` when `q = p - 1`. -/
noncomputable def shiftedFormIso (q p : ℤ) (h_qp : q = p + (-1 : ℤ)) (x : X) :
    (stalkFunctor f x).obj ((ordinaryComplex f)⟦(-1 : ℤ)⟧.X p) ≅
      (stalkFunctor f x).obj ((ordinaryComplex f).X q) :=
  (stalkFunctor f x).mapIso
    ((ordinaryComplex f).shiftFunctorObjXIso (-1 : ℤ) p q h_qp)

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
