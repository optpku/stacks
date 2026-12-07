module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Total
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation

/-!
# Total twist algebras

This file defines explicit presentations of the integral and nonnegative total twist algebras
on a projective spectrum, together with their comparison map.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjSpec

/-- The naturally graded algebra formed by restricting an integral twist algebra to
nonnegative degrees. -/
noncomputable def nonnegativeTwistAlgebra (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) :
    SheafOfModules.RingedSite.GradedAlgebraSheaf A.proj.sheaf ℕ :=
  SheafOfModules.RingedSite.GradedAlgebraSheaf.reindex
    (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst twists)
    Int.ofNatHom.toAddMonoidHom

/-- The naturally graded family formed by the nonnegative twists of an integral twist
algebra. -/
def nonnegativeTwists (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) : GradedObject ℕ A.proj.Modules :=
  fun n : ℕ ↦
    @ProjTwistAlgebra.actualTwist A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst twists (n : ℤ)

/-- The canonical integral coproduct of the actual twists. -/
noncomputable abbrev integerTwistModule (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) : A.proj.Modules :=
  SheafOfModules.RingedSite.GradedAlgebraSheaf.totalModule A.proj.sheaf
    (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst twists)

/-- The canonical inclusion of the nonnegative coproduct into the integral coproduct.
This is defined by its values on summands, independently of `TwistTotals`. -/
noncomputable def nonnegativeToIntegerModule (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) :
    (∐ nonnegativeTwists A twists) ⟶ integerTwistModule A twists :=
  Sigma.desc fun n => Sigma.ι
    (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject (n : ℤ)

/-- The coproduct inclusion is the identity on each nonnegative homogeneous piece. -/
@[reassoc (attr := simp)]
theorem ι_nonnegativeToIntegerModule (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) (n : ℕ) :
    Sigma.ι (nonnegativeTwists A twists) n ≫ nonnegativeToIntegerModule A twists =
      Sigma.ι
        (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject (n : ℤ) := by
  exact Sigma.ι_desc (fun n : ℕ => Sigma.ι
    (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject (n : ℤ)) n

namespace CanonicalTotals

open SheafOfModules.RingedSite.GradedAlgebraSheaf

variable (A : Scheme.Hom.AbsoluteProjModel)
variable (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
  A.gradeAddSubgroupClass A.grading A.grading_inst)

/-- The integral algebra of actual Serre twists. -/
abbrev graded :=
  @ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
    A.gradeAddSubgroupClass A.grading A.grading_inst twists

/-- Serre twist multiplication is ordinarily commutative, with no Koszul sign. -/
theorem integer_commutative : (graded A twists).IsCommutative := by
  letI := A.gradeSetLike
  letI := A.gradeAddSubgroupClass
  letI := A.grading_inst
  change twists.algebra.IsCommutative
  rw [twists.algebra_eq_serre]
  constructor
  intro U a b x y
  apply AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra.WithScalars.section_heq_of_val_eq
    A.grading (AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading A.grading)
    (add_comm a b) U
  intro p
  exact _root_.mul_comm (x.1 p).1 (y.1 p).1

/-- Restriction to nonnegative degrees preserves ordinary commutativity. -/
theorem nonnegative_commutative : (nonnegativeTwistAlgebra A twists).IsCommutative := by
  constructor
  intro U n m x y
  have h := (integer_commutative A twists).mul_comm U (n : ℤ) (m : ℤ) x y
  change HEq (reindexMul (graded A twists) Int.ofNatHom.toAddMonoidHom U n m x y)
    (reindexMul (graded A twists) Int.ofNatHom.toAddMonoidHom U m n y x)
  have transport (n m : ℕ) (k l : ℤ) (e : k = l)
      (f : ((graded A twists) (n : ℤ)).val.obj U →ₗ[A.proj.sheaf.obj.obj U]
        ((graded A twists) (m : ℤ)).val.obj U →ₗ[A.proj.sheaf.obj.obj U]
          ((graded A twists) k).val.obj U)
      (x : ((graded A twists) (n : ℤ)).val.obj U)
      (y : ((graded A twists) (m : ℤ)).val.obj U) :
      HEq ((Eq.mp (congrArg (fun k =>
        ((graded A twists) (n : ℤ)).val.obj U →ₗ[A.proj.sheaf.obj.obj U]
          ((graded A twists) (m : ℤ)).val.obj U →ₗ[A.proj.sheaf.obj.obj U]
            ((graded A twists) k).val.obj U) e) f) x y) (f x y) := by
    cases e
    rfl
  exact (transport n m _ _ (Int.ofNatHom.toAddMonoidHom.map_add n m).symm
    ((graded A twists).mul U (n : ℤ) (m : ℤ)) x y).trans
      (h.trans (transport m n _ _ (Int.ofNatHom.toAddMonoidHom.map_add m n).symm
        ((graded A twists).mul U (m : ℤ) (n : ℤ)) y x).symm)


/-- The integral total ring sheaf, with coproduct carrier and homogeneous product. -/
noncomputable abbrev integerAlgebra : Under A.proj.sheaf := by
  letI : (graded A twists).IsCommutative := integer_commutative A twists
  exact IndexedTotal.algebra.{0, 0, 0} A.proj.sheaf (graded A twists)
    (hcomm := integer_commutative A twists)

/-- The nonnegative total ring sheaf built by the same coproduct construction. -/
noncomputable abbrev nonnegativeAlgebra : Under A.proj.sheaf := by
  letI : (nonnegativeTwistAlgebra A twists).IsCommutative := nonnegative_commutative A twists
  exact IndexedTotal.algebra.{0, 0, 0} A.proj.sheaf (nonnegativeTwistAlgebra A twists)

/-- The integral total of quasi-coherent twists is quasi-coherent. -/
theorem integer_quasicoherent :
    Scheme.qcAlgebraUnderProperty A.proj (integerAlgebra A twists) := by
  letI := A.gradeSetLike
  letI := A.gradeAddSubgroupClass
  letI := A.grading_inst
  letI : (graded A twists).IsCommutative := integer_commutative A twists
  have h := Scheme.Modules.isQuasicoherent_coproduct (graded A twists).toGradedObject
    (fun d => twists.isQuasicoherent d)
  obtain ⟨q⟩ := h.nonempty_quasicoherentData
  exact ⟨⟨q.ofIsIso (IndexedTotal.underlyingIso.{0, 0, 0} A.proj.sheaf (graded A twists)
    (hcomm := integer_commutative A twists)).hom⟩⟩

/-- The nonnegative total of quasi-coherent twists is quasi-coherent. -/
theorem nonnegative_quasicoherent :
    Scheme.qcAlgebraUnderProperty A.proj (nonnegativeAlgebra A twists) := by
  letI := A.gradeSetLike
  letI := A.gradeAddSubgroupClass
  letI := A.grading_inst
  letI : (nonnegativeTwistAlgebra A twists).IsCommutative := nonnegative_commutative A twists
  have h := Scheme.Modules.isQuasicoherent_coproduct
    (nonnegativeTwistAlgebra A twists).toGradedObject
    (fun d => twists.isQuasicoherent (d : ℤ))
  obtain ⟨q⟩ := h.nonempty_quasicoherentData
  exact ⟨⟨q.ofIsIso
    (IndexedTotal.underlyingIso A.proj.sheaf (nonnegativeTwistAlgebra A twists)).hom⟩⟩

/-- The canonical quasi-coherent integral total. -/
noncomputable def integer : A.proj.QcAlgebraUnder :=
  ⟨integerAlgebra A twists, integer_quasicoherent A twists⟩

/-- The canonical quasi-coherent nonnegative total. -/
noncomputable def nonnegative : A.proj.QcAlgebraUnder :=
  ⟨nonnegativeAlgebra A twists, nonnegative_quasicoherent A twists⟩

/-- On sections, the algebra inclusion is the map induced by coproduct inclusions. -/
noncomputable def inclusionFunction (U : (A.proj.Opens)ᵒᵖ) :
    (nonnegativeAlgebra A twists).right.obj.obj U →
      (integerAlgebra A twists).right.obj.obj U :=
  fun x => ((nonnegativeToIntegerModule A twists).val.app U).hom x

/-- The coproduct inclusion preserves the total unit. -/
theorem inclusion_one (U : (A.proj.Opens)ᵒᵖ) :
    inclusionFunction A twists U 1 = 1 := by
  change ((nonnegativeToIntegerModule A twists).val.app U).hom
    (((Sigma.ι (nonnegativeTwists A twists) 0).val.app U).hom
      ((nonnegativeTwistAlgebra A twists).one U)) = _
  have h := congrArg (fun f => (f.val.app U).hom
    ((nonnegativeTwistAlgebra A twists).one U))
    (ι_nonnegativeToIntegerModule A twists 0)
  exact h

/-- The coproduct inclusion preserves homogeneous total multiplication. -/
theorem inclusion_mul (U : (A.proj.Opens)ᵒᵖ)
    (x y : (nonnegativeAlgebra A twists).right.obj.obj U) :
    inclusionFunction A twists U (x * y) =
      inclusionFunction A twists U x * inclusionFunction A twists U y := sorry

/-- The ring homomorphism underlying the total inclusion. -/
noncomputable def inclusionApp (U : (A.proj.Opens)ᵒᵖ) :
    (nonnegativeAlgebra A twists).right.obj.obj U ⟶
      (integerAlgebra A twists).right.obj.obj U :=
  CommRingCat.ofHom (R := (nonnegativeAlgebra A twists).right.obj.obj U)
    (S := (integerAlgebra A twists).right.obj.obj U)
    { toFun := inclusionFunction A twists U
      map_zero' := ((nonnegativeToIntegerModule A twists).val.app U).hom.map_zero
      map_add' := ((nonnegativeToIntegerModule A twists).val.app U).hom.map_add
      map_one' := inclusion_one A twists U
      map_mul' := inclusion_mul A twists U }

/-- The ring inclusion commutes with restrictions. -/
theorem inclusion_naturality {U V : (A.proj.Opens)ᵒᵖ} (f : U ⟶ V) :
    (nonnegativeAlgebra A twists).right.obj.map f ≫ inclusionApp A twists V =
      inclusionApp A twists U ≫ (integerAlgebra A twists).right.obj.map f := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact PresheafOfModules.naturality_apply (nonnegativeToIntegerModule A twists).val f x

/-- The map of ring sheaves given by inclusion of nonnegative summands. -/
noncomputable def inclusionSheaf :
    (nonnegativeAlgebra A twists).right ⟶ (integerAlgebra A twists).right :=
  ObjectProperty.homMk
    { app := inclusionApp A twists
      naturality := fun _ _ f => inclusion_naturality A twists f }

/-- The coproduct inclusion respects the degree-zero scalar maps. -/
theorem inclusion_over :
    (nonnegativeAlgebra A twists).hom ≫ inclusionSheaf A twists =
      (integerAlgebra A twists).hom := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change ((nonnegativeToIntegerModule A twists).val.app U).hom (r • _) = r • _
  rw [map_smul]
  exact congrArg (fun z => r • z) (inclusion_one A twists U)

/-- The canonical map between the two quasi-coherent total algebras. -/
noncomputable def inclusion : nonnegative A twists ⟶ integer A twists :=
  ObjectProperty.homMk (Under.homMk (inclusionSheaf A twists) (inclusion_over A twists))

/-- The integral total has the original coproduct as underlying module. -/
noncomputable def integerIso :
    (∐ (graded A twists).toGradedObject) ≅
      Scheme.QcAlgebraUnder.underlyingModule A.proj (integer A twists) := by
  letI : (graded A twists).IsCommutative := integer_commutative A twists
  exact IndexedTotal.underlyingIso.{0, 0, 0} A.proj.sheaf (graded A twists)
    (hcomm := integer_commutative A twists)

/-- The nonnegative total has the original coproduct as underlying module. -/
noncomputable def nonnegativeIso :
    (∐ nonnegativeTwists A twists) ≅
      Scheme.QcAlgebraUnder.underlyingModule A.proj (nonnegative A twists) := by
  letI : (nonnegativeTwistAlgebra A twists).IsCommutative := nonnegative_commutative A twists
  exact IndexedTotal.underlyingIso.{0, 0, 0} A.proj.sheaf (nonnegativeTwistAlgebra A twists)

/-- The algebra inclusion is the original coproduct inclusion on each homogeneous piece. -/
theorem inclusion_ι (n : ℕ) :
    Sigma.ι (nonnegativeTwists A twists) n ≫ (nonnegativeIso A twists).hom ≫
        Scheme.QcAlgebraUnder.underlyingModuleMap A.proj (inclusion A twists) =
      Sigma.ι (graded A twists).toGradedObject (n : ℤ) ≫ (integerIso A twists).hom := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have transport {P : Sheaf (Opens.grothendieckTopology A.proj) CommRingCat}
      {f g : A.proj.sheaf ⟶ P} (h : f = g) (M : A.proj.Modules)
      (N : SheafOfModules.RingedSite.ringedSiteModuleCategory
        (Opens.grothendieckTopology A.proj) P)
      (m : M ⟶ (SheafOfModules.RingedSite.restrictionAlong f).obj N)
      (V : A.proj.Opensᵒᵖ) (z : M.val.obj V) :
      ((h ▸ m).val.app V).hom z = (m.val.app V).hom z := by
    cases h
    rfl
  change ((Scheme.QcAlgebraUnder.underlyingModuleMap A.proj (inclusion A twists)).val.app U).hom
    (((Sigma.ι (nonnegativeTwists A twists) n).val.app U).hom x) =
      ((Sigma.ι (graded A twists).toGradedObject (n : ℤ)).val.app U).hom x
  dsimp only [Scheme.QcAlgebraUnder.underlyingModuleMap, id]
  rw (config := { transparency := .all }) [transport]
  exact congrArg (fun f => (f.val.app U).hom x)
    (ι_nonnegativeToIntegerModule A twists n)

end CanonicalTotals

/-- Explicit algebra presentations of the integral and nonnegative sums of twists on
`Proj(A)`. -/
structure TwistTotals (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) where
  /-- The quasi-coherent algebra `⊕ (m : ℤ), 𝒪(m)`. -/
  integer : A.proj.QcAlgebraUnder
  /-- The quasi-coherent algebra `⊕ (m : ℕ), 𝒪(m)`. -/
  nonnegative : A.proj.QcAlgebraUnder
  /-- The inclusion of the nonnegative sum into the integral sum. -/
  inclusion : nonnegative ⟶ integer
  /-- The underlying module of the integral algebra is the direct sum of all twists. -/
  integerIso :
    (GradedObject.Total.functor (I := ℤ) (C := A.proj.Modules)).obj
        (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject ≅
      Scheme.QcAlgebraUnder.underlyingModule A.proj integer
  /-- The underlying module of the nonnegative algebra is the direct sum of the nonnegative
  twists. -/
  nonnegativeIso :
    (GradedObject.Total.functor (I := ℕ) (C := A.proj.Modules)).obj
        (nonnegativeTwists A twists) ≅
      Scheme.QcAlgebraUnder.underlyingModule A.proj nonnegative
  /-- The integral direct-sum presentation carries the degree-zero twist unit to the unit of
  the presented algebra. -/
  integer_one : ∀ U : (A.proj.Opens)ᵒᵖ,
    (((Sigma.ι
        (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
        0 ≫ integerIso.hom).val.app U).hom
      ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
        A.gradeAddSubgroupClass A.grading A.grading_inst twists).one U) :
      (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U) =
      (1 : (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U)
  /-- The integral direct-sum presentation carries homogeneous twist multiplication to
  multiplication in the presented algebra. -/
  integer_mul : ∀ (U : (A.proj.Opens)ᵒᵖ) (a b : ℤ)
      (x : ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
        A.gradeAddSubgroupClass A.grading A.grading_inst twists) a).val.obj U)
      (y : ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
        A.gradeAddSubgroupClass A.grading A.grading_inst twists) b).val.obj U),
    (((Sigma.ι
        (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
        (a + b) ≫ integerIso.hom).val.app U).hom
      ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
        A.gradeAddSubgroupClass A.grading A.grading_inst twists).mul U a b x y) :
      (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U) =
      (fun (x y : (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U) ↦ x * y)
        (((Sigma.ι
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
          a ≫ integerIso.hom).val.app U).hom x)
        (((Sigma.ι
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
          b ≫ integerIso.hom).val.app U).hom y)
  /-- The nonnegative direct-sum presentation carries the degree-zero twist unit to the unit
  of the presented algebra. -/
  nonnegative_one : ∀ U : (A.proj.Opens)ᵒᵖ,
    (((Sigma.ι (nonnegativeTwists A twists) 0 ≫ nonnegativeIso.hom).val.app U).hom
      ((nonnegativeTwistAlgebra A twists).one U) :
      (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U) =
      (1 : (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U)
  /-- The nonnegative direct-sum presentation carries homogeneous twist multiplication to
  multiplication in the presented algebra. -/
  nonnegative_mul : ∀ (U : (A.proj.Opens)ᵒᵖ) (a b : ℕ)
      (x : ((nonnegativeTwistAlgebra A twists) a).val.obj U)
      (y : ((nonnegativeTwistAlgebra A twists) b).val.obj U),
    (((Sigma.ι (nonnegativeTwists A twists) (a + b) ≫
        nonnegativeIso.hom).val.app U).hom
      ((nonnegativeTwistAlgebra A twists).mul U a b x y) :
      (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U) =
      (fun (x y : (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U) ↦ x * y)
        (((Sigma.ι (nonnegativeTwists A twists) a ≫
          nonnegativeIso.hom).val.app U).hom x)
        (((Sigma.ι (nonnegativeTwists A twists) b ≫
          nonnegativeIso.hom).val.app U).hom y)
  /-- On every nonnegative summand, the algebra inclusion is the canonical inclusion into the
  integral direct sum. -/
  inclusion_ι : ∀ n : ℕ,
    Sigma.ι (nonnegativeTwists A twists) n ≫ nonnegativeIso.hom ≫
      Scheme.QcAlgebraUnder.underlyingModuleMap A.proj inclusion =
      Sigma.ι
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
          (n : ℤ) ≫ integerIso.hom

namespace TwistTotals

/-- Construct both total twist algebras and their inclusion from the twists themselves.
No total algebra or comparison is supplied by the caller. -/
noncomputable def canonical (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst) : TwistTotals A twists := by
  letI := CanonicalTotals.integer_commutative A twists
  letI := CanonicalTotals.nonnegative_commutative A twists
  exact
    { integer := CanonicalTotals.integer A twists
      nonnegative := CanonicalTotals.nonnegative A twists
      inclusion := CanonicalTotals.inclusion A twists
      integerIso := CanonicalTotals.integerIso A twists
      nonnegativeIso := CanonicalTotals.nonnegativeIso A twists
      integer_one := SheafOfModules.RingedSite.GradedAlgebraSheaf.IndexedTotal.ι_one.{0, 0, 0} A.proj.sheaf (CanonicalTotals.graded A twists)
        (hcomm := CanonicalTotals.integer_commutative A twists)
      integer_mul := SheafOfModules.RingedSite.GradedAlgebraSheaf.IndexedTotal.ι_mul.{0, 0, 0} A.proj.sheaf (CanonicalTotals.graded A twists)
        (hcomm := CanonicalTotals.integer_commutative A twists)
      nonnegative_one := SheafOfModules.RingedSite.GradedAlgebraSheaf.IndexedTotal.ι_one.{0, 0, 0} A.proj.sheaf (nonnegativeTwistAlgebra A twists)
      nonnegative_mul := SheafOfModules.RingedSite.GradedAlgebraSheaf.IndexedTotal.ι_mul.{0, 0, 0} A.proj.sheaf (nonnegativeTwistAlgebra A twists)
      inclusion_ι := CanonicalTotals.inclusion_ι A twists }


/-- Construct the two total twist algebras from their explicit algebra objects, direct-sum
presentations, and inclusion compatibility. -/
def of (A : Scheme.Hom.AbsoluteProjModel)
    (twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst)
    (integer nonnegative : A.proj.QcAlgebraUnder) (inclusion : nonnegative ⟶ integer)
    (integerIso :
      (GradedObject.Total.functor (I := ℤ) (C := A.proj.Modules)).obj
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject ≅
        Scheme.QcAlgebraUnder.underlyingModule A.proj integer)
    (nonnegativeIso :
      (GradedObject.Total.functor (I := ℕ) (C := A.proj.Modules)).obj
          (nonnegativeTwists A twists) ≅
        Scheme.QcAlgebraUnder.underlyingModule A.proj nonnegative)
    (integer_one : ∀ U : (A.proj.Opens)ᵒᵖ,
      (((Sigma.ι
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
          0 ≫ integerIso.hom).val.app U).hom
        ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists).one U) :
        (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U) =
        (1 : (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U))
    (integer_mul : ∀ (U : (A.proj.Opens)ᵒᵖ) (a b : ℤ)
        (x : ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists) a).val.obj U)
        (y : ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists) b).val.obj U),
      (((Sigma.ι
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
          (a + b) ≫ integerIso.hom).val.app U).hom
        ((@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
          A.gradeAddSubgroupClass A.grading A.grading_inst twists).mul U a b x y) :
        (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U) =
        (fun (x y : (Scheme.QcAlgebraUnder.sheaf A.proj integer).1.obj U) ↦ x * y)
          (((Sigma.ι
            (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
              A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
            a ≫ integerIso.hom).val.app U).hom x)
          (((Sigma.ι
            (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
              A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
            b ≫ integerIso.hom).val.app U).hom y))
    (nonnegative_one : ∀ U : (A.proj.Opens)ᵒᵖ,
      (((Sigma.ι (nonnegativeTwists A twists) 0 ≫ nonnegativeIso.hom).val.app U).hom
        ((nonnegativeTwistAlgebra A twists).one U) :
        (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U) =
        (1 : (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U))
    (nonnegative_mul : ∀ (U : (A.proj.Opens)ᵒᵖ) (a b : ℕ)
        (x : ((nonnegativeTwistAlgebra A twists) a).val.obj U)
        (y : ((nonnegativeTwistAlgebra A twists) b).val.obj U),
      (((Sigma.ι (nonnegativeTwists A twists) (a + b) ≫
          nonnegativeIso.hom).val.app U).hom
        ((nonnegativeTwistAlgebra A twists).mul U a b x y) :
        (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U) =
        (fun (x y : (Scheme.QcAlgebraUnder.sheaf A.proj nonnegative).1.obj U) ↦ x * y)
          (((Sigma.ι (nonnegativeTwists A twists) a ≫
            nonnegativeIso.hom).val.app U).hom x)
          (((Sigma.ι (nonnegativeTwists A twists) b ≫
            nonnegativeIso.hom).val.app U).hom y))
    (inclusion_ι : ∀ n : ℕ,
      Sigma.ι (nonnegativeTwists A twists) n ≫ nonnegativeIso.hom ≫
          Scheme.QcAlgebraUnder.underlyingModuleMap A.proj inclusion =
        Sigma.ι
            (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
              A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
            (n : ℤ) ≫ integerIso.hom) :
    TwistTotals A twists where
  integer := integer
  nonnegative := nonnegative
  inclusion := inclusion
  integerIso := integerIso
  nonnegativeIso := nonnegativeIso
  integer_one := integer_one
  integer_mul := integer_mul
  nonnegative_one := nonnegative_one
  nonnegative_mul := nonnegative_mul
  inclusion_ι := inclusion_ι

/-- The inclusion of total twist algebras agrees with the canonical inclusion on every
nonnegative homogeneous summand. -/
theorem inclusion_ι_apply {A : Scheme.Hom.AbsoluteProjModel}
    {twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
      A.gradeAddSubgroupClass A.grading A.grading_inst}
    (T : TwistTotals A twists) (n : ℕ) :
    Sigma.ι (nonnegativeTwists A twists) n ≫ T.nonnegativeIso.hom ≫
        Scheme.QcAlgebraUnder.underlyingModuleMap A.proj T.inclusion =
      Sigma.ι
          (@ProjTwistAlgebra.algebra A.ring A.grade A.ring.commRing A.gradeSetLike
            A.gradeAddSubgroupClass A.grading A.grading_inst twists).toGradedObject
          (n : ℤ) ≫ T.integerIso.hom := sorry

end TwistTotals

end AlgebraicGeometry.ProjSpec
