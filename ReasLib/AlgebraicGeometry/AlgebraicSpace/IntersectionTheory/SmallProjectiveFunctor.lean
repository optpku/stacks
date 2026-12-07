module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveQuotientFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import Mathlib.Logic.Small.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Tensor

/-! A small carrier for the actual projective quotient functor, using kernel codes.
Smallness is proved from a specified injective map, not a projective-space selector.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.SmallProjectiveFunctor
variable {S : Scheme.{u}} {X : AlgebraicSpace S} (E : X.Modules)

def testObject (T : Over S) (g : ofOver T ⟶ X) : Over X := Over.mk g

/-- The Yoneda inverse of an actual scheme-valued base point. -/
def homOfPoint {T : Over S} (x : X.functorOfPoints.obj (op T)) : ofOver T ⟶ X :=
  yonedaEquiv.symm x

/-- Source-dependent kernel submodules of the actual scheme restriction of g*E. -/
abbrev KernelCode (T : Over S) (g : ofOver T ⟶ X) :=
  ∀ U : T.left.Opens, Submodule (T.left.ringCatSheaf.obj.obj (op U))
    (((Modules.restrictToScheme T).obj ((Modules.pullback g).obj E)).val.obj (op U))

def kernelCode (T : Over S) (g : ofOver T ⟶ X)
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)) : KernelCode E T g :=
  fun U ↦ LinearMap.ker (((Modules.restrictToScheme T).map q.hom).val.app (op U)).hom

theorem kernelCode_rel (T : Over S) (g : ofOver T ⟶ X)
    {q q' : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)}
    (h : CategoryTheory.InvertibleQuotient.Rel q q') : kernelCode E T g q = kernelCode E T g q' := by
  obtain ⟨i, hi⟩ := h
  funext U
  have hinj : Function.Injective
      (((Modules.restrictToScheme T).map i.hom).val.app (op U)).hom :=
    (ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation T.left.ringCatSheaf (op U)).mapIso
        ((Modules.restrictToScheme T).mapIso i)).hom).1
  have hcomp (x) :
      (((Modules.restrictToScheme T).map i.hom).val.app (op U)).hom
        ((((Modules.restrictToScheme T).map q.hom).val.app (op U)).hom x) =
      (((Modules.restrictToScheme T).map q'.hom).val.app (op U)).hom x := by
    have hh := congrArg (fun f ↦ (f.val.app (op U)).hom x)
      (congrArg (Modules.restrictToScheme T).map hi)
    rw [Functor.map_comp] at hh
    exact hh
  apply Submodule.ext
  intro x
  change _ = 0 ↔ _ = 0
  constructor
  · intro hx
    rw [← hcomp, hx, map_zero]
  · intro hx
    apply hinj
    rw [map_zero, hcomp]
    exact hx

def classCode (T : Over S) (g : ofOver T ⟶ X) :
    ProjectiveQuotientFunctor.Point E (testObject T g) → KernelCode E T g :=
  Quotient.lift (kernelCode E T g) (fun _ _ ↦ kernelCode_rel E T g)

/-- A represented quotient class is coded by its actual sectionwise kernel. -/
@[simp]
theorem classCode_mk (T : Over S) (g : ofOver T ⟶ X)
    (q : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E)) :
    classCode E T g (CategoryTheory.InvertibleQuotient.IsoClass.mk q) =
      kernelCode E T g q := rfl

/-- Epimorphic quotients of the same QCoh module are determined up to compatible
isomorphism by their kernel. Zariski restriction is faithful on these QCoh objects. -/
theorem classCode_injective [E.IsQuasicoherent] (T : Over S) (g : ofOver T ⟶ X) :
    Function.Injective (classCode E T g) := by
  intro p p'
  refine Quotient.inductionOn₂ p p' ?_
  intro q q' h
  change kernelCode E T g q = kernelCode E T g q' at h
  letI : isInvertibleObject q.object := q.isInvertible
  letI : isInvertibleObject q'.object := q'.isInvertible
  letI : Epi q.hom := q.hom_epi
  letI : Epi q'.hom := q'.hom_epi
  have factor_zero
      (r r' : CategoryTheory.InvertibleQuotient ((Modules.pullback g).obj E))
      (hr : kernelCode E T g r = kernelCode E T g r') :
      CategoryTheory.Limits.kernel.ι r.hom ≫ r'.hom = 0 := by
    letI : isInvertibleObject r.object := r.isInvertible
    letI : isInvertibleObject r'.object := r'.isInvertible
    let K : QCoh (ofOver T) := ⟨CategoryTheory.Limits.kernel r.hom, inferInstance⟩
    let L : QCoh (ofOver T) := ⟨r'.object, inferInstance⟩
    let f : K ⟶ L := ⟨CategoryTheory.Limits.kernel.ι r.hom ≫ r'.hom⟩
    have hf : f = 0 := by
      apply (QCoh.restrictToScheme T).map_injective
      ext U x
      change (((Modules.restrictToScheme T).map
        (CategoryTheory.Limits.kernel.ι r.hom ≫ r'.hom)).val.app (op U)).hom x = 0
      rw [Functor.map_comp]
      have hx : (((Modules.restrictToScheme T).map
          (CategoryTheory.Limits.kernel.ι r.hom)).val.app (op U)).hom x ∈
          kernelCode E T g r U := by
        change _ = 0
        have hc := congrArg (fun k ↦ (k.val.app (op U)).hom x)
          (congrArg (Modules.restrictToScheme T).map
            (CategoryTheory.Limits.kernel.condition r.hom))
        rw [Functor.map_comp] at hc
        exact hc
      rw [hr] at hx
      exact hx
    exact congrArg (fun k : K ⟶ L ↦ k.hom) hf
  apply Quotient.sound
  refine ⟨{ hom := CategoryTheory.Abelian.epiDesc q.hom q'.hom (factor_zero q q' h)
            inv := CategoryTheory.Abelian.epiDesc q'.hom q.hom (factor_zero q' q h.symm)
            hom_inv_id := ?_
            inv_hom_id := ?_ }, ?_⟩
  · apply (cancel_epi q.hom).1
    simp
  · apply (cancel_epi q'.hom).1
    simp
  · exact CategoryTheory.Abelian.comp_epiDesc _ _ _

variable [E.IsQuasicoherent]

instance pointSmall (T : Over S) (g : ofOver T ⟶ X) :
    Small.{u} (ProjectiveQuotientFunctor.Point E (testObject T g)) :=
  small_of_injective (classCode_injective E T g)

/-- Small quotient points are the actual kernel codes attained by invertible quotients. -/
abbrev SmallPoint (T : Over S) (g : ofOver T ⟶ X) : Type u :=
  Set.range (classCode E T g)

/-- Identify a quotient class with its attained kernel code. The inverse uses only the
representative whose existence is supplied by the input range-membership witness. -/
def pointEquiv (T : Over S) (g : ofOver T ⟶ X) :
    ProjectiveQuotientFunctor.Point E (testObject T g) ≃ SmallPoint E T g :=
  Equiv.ofInjective (classCode E T g) (classCode_injective E T g)

/-- The small point attached to a quotient class has its actual kernel code as value. -/
@[simp]
theorem pointEquiv_val (T : Over S) (g : ofOver T ⟶ X)
    (q : ProjectiveQuotientFunctor.Point E (testObject T g)) :
    (pointEquiv E T g q).val = classCode E T g q := rfl

/-- Small quotient points are determined by the kernels of their actual quotient classes. -/
@[ext]
theorem smallPoint_ext (T : Over S) (g : ofOver T ⟶ X)
    {p q : SmallPoint E T g}
    (h : classCode E T g ((pointEquiv E T g).symm p) =
      classCode E T g ((pointEquiv E T g).symm q)) : p = q := by
  apply (pointEquiv E T g).symm.injective
  exact classCode_injective E T g h

def overArrow {T U : Over S} (a : U ⟶ T) (g : ofOver T ⟶ X) :
    testObject U (ofOverMap a ≫ g) ⟶ testObject T g :=
  Over.homMk (ofOverMap a) rfl

def restrict {T U : Over S} (a : U ⟶ T) (g : ofOver T ⟶ X) :
    SmallPoint E T g → SmallPoint E U (ofOverMap a ≫ g) :=
  fun q ↦ pointEquiv E U (ofOverMap a ≫ g)
    (ProjectiveQuotientFunctor.restrict E (overArrow a g) ((pointEquiv E T g).symm q))

/-- Decoding the specified restriction recovers the actual restricted quotient class. -/
@[simp]
theorem pointEquiv_symm_restrict {T U : Over S} (a : U ⟶ T) (g : ofOver T ⟶ X)
    (q : SmallPoint E T g) :
    (pointEquiv E U (ofOverMap a ≫ g)).symm (restrict E a g q) =
      ProjectiveQuotientFunctor.restrict E (overArrow a g) ((pointEquiv E T g).symm q) :=
  (pointEquiv E U (ofOverMap a ≫ g)).symm_apply_apply _

/-- Encoding an actual restricted class agrees with restriction of its encoding. -/
@[simp]
theorem restrict_pointEquiv {T U : Over S} (a : U ⟶ T) (g : ofOver T ⟶ X)
    (q : ProjectiveQuotientFunctor.Point E (testObject T g)) :
    restrict E a g (pointEquiv E T g q) =
      pointEquiv E U (ofOverMap a ≫ g)
        (ProjectiveQuotientFunctor.restrict E (overArrow a g) q) := by
  simp only [restrict, Equiv.symm_apply_apply]

/-- Honest total carrier in Type u: actual base points and actual small quotient classes. -/
def Point (T : Over S) : Type u :=
  Σ x : X.functorOfPoints.obj (op T), SmallPoint E T (homOfPoint x)

theorem homOfPoint_restrict {T U : Over S} (a : U ⟶ T) (x : X.functorOfPoints.obj (op T)) :
    ofOverMap a ≫ homOfPoint x = homOfPoint (X.functorOfPoints.map a.op x) := by
  exact (yonedaEquiv_symm_map a.op x).symm

def map {T U : Over S} (a : U ⟶ T) (p : Point E T) : Point E U :=
  ⟨X.functorOfPoints.map a.op p.1,
    (homOfPoint_restrict a p.1) ▸ restrict E a (homOfPoint p.1) p.2⟩

theorem map_id (T : Over S) (p : Point E T) : map E (𝟙 T) p = p := by
  sorry

theorem map_comp {T U V : Over S} (a : V ⟶ U) (b : U ⟶ T) (p : Point E T) :
    map E (a ≫ b) p = map E a (map E b p) := by
  sorry

def functor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := Point E T.unop
  map a := TypeCat.ofHom (map E a.unop)
  map_id T := by ext p; exact map_id E T.unop p
  map_comp a b := by ext p; exact map_comp E b.unop a.unop p

def baseMap : functor E ⟶ X.functorOfPoints where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.SmallProjectiveFunctor
