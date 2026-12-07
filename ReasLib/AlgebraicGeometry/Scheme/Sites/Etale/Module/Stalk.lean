module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.Algebra.Homology.CochainComplex.KFlat

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

private theorem hasSheafCompose_moduleForget_stalk :
    X.smallEtaleTopology.HasSheafCompose
      (CategoryTheory.forget (ModuleCat.{u} Λ)) := by
  let e : coyoneda.obj (Opposite.op (ModuleCat.of Λ Λ)) ≅
      CategoryTheory.forget (ModuleCat.{u} Λ) :=
    NatIso.ofComponents (fun M ↦ Equiv.toIso
      { toFun := fun (f : ModuleCat.of Λ Λ ⟶ M) ↦ f.hom (1 : Λ)
        invFun := fun (m : M) ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)
        left_inv := by
          intro f
          apply ModuleCat.hom_ext
          apply LinearMap.ext_ring
          simp
        right_inv := by intro m; simp })
      (by intro M N f; ext g; rfl)
  constructor
  intro P hP
  apply (isSheaf_iff_isSheaf_of_type X.smallEtaleTopology _).mpr
  exact Presieve.isSheaf_iso X.smallEtaleTopology
    (Functor.isoWhiskerLeft P e) (hP (ModuleCat.of Λ Λ))

set_option backward.isDefEq.respectTransparency false in
/-- The stalk of a categorically flat module sheaf is a flat module. Tensoring
its stalk identifies with constant sheaf, tensor by the sheaf, then the fibre;
all three functors preserve finite limits. -/
theorem flat_sheafFiber_of_isFlat
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    [CategoryTheory.MonoidalCategory.IsFlat F]
    (point : CategoryTheory.GrothendieckTopology.Point.{u} X.smallEtaleTopology) :
    Module.Flat Λ ((point.sheafFiber (A := ModuleCat.{u} Λ)).obj F) := by
  letI : ∀ M : ModuleCat.{u} Λ, CategoryTheory.Limits.PreservesColimits
      (CategoryTheory.MonoidalCategory.tensorRight M) := fun M =>
    CategoryTheory.Limits.preservesColimits_of_natIso
      (CategoryTheory.BraidedCategory.tensorLeftIsoTensorRight M)
  let L := constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  let P := point.sheafFiber (A := ModuleCat.{u} Λ)
  letI : CategoryTheory.Limits.PreservesFiniteLimits L :=
    CategoryTheory.Limits.comp_preservesFiniteLimits _ _
  letI : CategoryTheory.Limits.PreservesFiniteLimits
      (L ⋙ CategoryTheory.MonoidalCategory.tensorRight F ⋙ P) :=
    CategoryTheory.Limits.comp_preservesFiniteLimits _ _
  let e : L ⋙ CategoryTheory.MonoidalCategory.tensorRight F ⋙ P ≅
      CategoryTheory.MonoidalCategory.tensorRight (P.obj F) :=
    (Functor.isoWhiskerLeft L (Functor.Monoidal.commTensorRight P F)).symm ≪≫
      Functor.isoWhiskerRight (point.constantSheafCompFiberIso)
        (CategoryTheory.MonoidalCategory.tensorRight (P.obj F))
  exact (Module.Flat.iff_preservesFiniteLimits_tensorRight (P.obj F)).mpr
    (CategoryTheory.Limits.preservesFiniteLimits_of_natIso e)

/-- The geometric stalk complex of an étale module sheaf complex is obtained by applying the
canonical geometric fiber functor to its terms and differentials. -/
def moduleStalkComplex {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    CochainComplex (ModuleCat.{u} Λ) ℤ :=
  ((Scheme.pointSmallEtale geometricPoint).sheafFiber.mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K

section Tensor

open CategoryTheory.MonoidalCategory CategoryTheory.Limits ComplexShape

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Geometric stalks commute with the unbounded direct-sum tensor totalization.
The comparison is the inverse of the canonical totalized fiber tensorator;
its invertibility follows from preservation of colimits by the fiber functor. -/
def moduleTensorStalkComplexIso {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    [HomologicalComplex.HasTensor K L] :
    moduleStalkComplex geometricPoint (HomologicalComplex.tensorObj K L) ≅
      HomologicalComplex.tensorObj (moduleStalkComplex geometricPoint K)
        (moduleStalkComplex geometricPoint L) := by
  let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
  letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
  letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  letI := Functor.Cochain.tensorComparison_isIso_of_preservesColimits P K L
  exact (asIso (Functor.Cochain.tensorComparison P K L)).symm

/-- The inverse total comparison restricts on each summand to the inverse of
`moduleTensorStalkIso`, followed by the stalk of the original inclusion. -/
@[reassoc]
theorem moduleTensorStalkComplexIso_inv_ι {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    [HomologicalComplex.HasTensor K L] (a b j : ℤ) (h : a + b = j) :
    HomologicalComplex.ιTensorObj (moduleStalkComplex geometricPoint K)
        (moduleStalkComplex geometricPoint L) a b j h ≫
      (moduleTensorStalkComplexIso geometricPoint K L).inv.f j =
    (Sheaf.moduleTensorStalkIso Λ (Scheme.pointSmallEtale geometricPoint)
      (K.X a) (L.X b)).inv ≫
      (Scheme.pointSmallEtale geometricPoint).sheafFiber.map
        (HomologicalComplex.ιTensorObj K L a b j h) := by
  letI : ((Scheme.pointSmallEtale geometricPoint).sheafFiber
      (A := ModuleCat.{u} Λ)).Additive := exactFunctor_le_additiveFunctor _ _ _
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
  letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  exact Functor.Cochain.ι_tensorComparison
    (Scheme.pointSmallEtale geometricPoint).sheafFiber K L a b j h

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison on each original tensor summand is exactly the
existing sheaf tensor/stalk comparison followed by the new summand inclusion. -/
@[reassoc]
theorem moduleTensorStalkComplexIso_hom_ι {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    [HomologicalComplex.HasTensor K L] (a b j : ℤ) (h : a + b = j) :
    (Scheme.pointSmallEtale geometricPoint).sheafFiber.map
        (HomologicalComplex.ιTensorObj K L a b j h) ≫
      (moduleTensorStalkComplexIso geometricPoint K L).hom.f j =
    (Sheaf.moduleTensorStalkIso Λ (Scheme.pointSmallEtale geometricPoint)
      (K.X a) (L.X b)).hom ≫
      HomologicalComplex.ιTensorObj (moduleStalkComplex geometricPoint K)
        (moduleStalkComplex geometricPoint L) a b j h := by
  apply (cancel_epi (Sheaf.moduleTensorStalkIso Λ
    (Scheme.pointSmallEtale geometricPoint) (K.X a) (L.X b)).inv).1
  rw [← Category.assoc, ← moduleTensorStalkComplexIso_inv_ι]
  simp only [Iso.inv_hom_id_assoc]
  rw [Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
  simp

end Tensor

section Acyclic

open CategoryTheory.Limits

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]

/-- Enough geometric points detect the zero fixed-coefficient module sheaf. -/
theorem moduleSheaf_isZero_iff_stalk
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsZero F ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        IsZero ((Scheme.pointSmallEtale geometricPoint).sheafFiber.obj F) := by
  constructor
  · intro h Ω _ _ geometricPoint
    exact (Scheme.pointSmallEtale geometricPoint).sheafFiber.map_isZero h
  · intro h
    letI := hasSheafCompose_moduleForget_stalk (Λ := Λ) (X := X)
    rw [IsZero.iff_id_eq_zero]
    apply (GeometricPoint.isConservativeFamily_toSmallEtalePoint X).jointlyFaithful
      (ModuleCat.{u} Λ) |>.map_injective
    rintro ⟨point, ⟨s⟩⟩
    letI := s.field
    letI := s.isAlgClosed
    exact (h s.K s.hom).eq_of_src _ _

/-- Geometric points reflect isomorphisms of fixed-coefficient module sheaves.
The reflection is inherited from the conservative family of small-étale points
after forgetting to presheaves of types. -/
theorem moduleSheaf_isIso_of_stalk
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (f : F ⟶ G)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        IsIso ((Scheme.pointSmallEtale geometricPoint).sheafFiber.map f)) :
    IsIso f := by
  letI := hasSheafCompose_moduleForget_stalk (Λ := Λ) (X := X)
  rw [(GeometricPoint.isConservativeFamily_toSmallEtalePoint X).jointlyReflectIsomorphisms
    (ModuleCat.{u} Λ) |>.isIso_iff]
  rintro ⟨_, ⟨s⟩⟩
  letI := s.field
  letI := s.isAlgClosed
  exact h s.K s.hom

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)] in
/-- The canonical geometric fiber preserves acyclicity. -/
theorem moduleStalkComplex_acyclic {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.Acyclic) : (moduleStalkComplex geometricPoint K).Acyclic := by
  intro j
  exact (hK j).map (Scheme.pointSmallEtale geometricPoint).sheafFiber

/-- A complex of fixed-coefficient module sheaves is acyclic exactly when all
its geometric stalk complexes are acyclic. -/
theorem moduleComplex_acyclic_iff_stalk
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    K.Acyclic ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (moduleStalkComplex geometricPoint K).Acyclic := by
  constructor
  · exact fun h Ω _ _ geometricPoint ↦ moduleStalkComplex_acyclic geometricPoint K h
  · intro h j
    rw [HomologicalComplex.exactAt_iff_isZero_homology, moduleSheaf_isZero_iff_stalk]
    intro Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    exact IsZero.of_iso ((h Ω geometricPoint j).isZero_homology)
      ((K.sc j).mapHomologyIso P).symm

/-- Exactness of a short complex of fixed-coefficient sheaves is detected at
geometric points, using exactness of fibers and the conservative family. -/
theorem moduleShortComplex_exact_iff_stalk
    (S : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    S.Exact ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (S.map (Scheme.pointSmallEtale geometricPoint).sheafFiber).Exact := by
  constructor
  · intro h Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    exact h.map P
  · intro h
    rw [ShortComplex.exact_iff_isZero_homology, moduleSheaf_isZero_iff_stalk]
    intro Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h Ω geometricPoint))
      (S.mapHomologyIso P).symm

end Acyclic

/-- An étale module sheaf is stalkwise flat if its canonical fiber at every algebraically
closed field-valued geometric point is a flat module. -/
def IsStalkwiseFlatModule (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (geometricPoint : Spec (.of Ω) ⟶ X),
    Module.Flat Λ
      (((Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)).obj F)

section Flat

open CategoryTheory.MonoidalCategory CategoryTheory.Limits

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Categorical flatness of a fixed-coefficient sheaf is equivalent to flatness
of all geometric stalks. -/
theorem moduleSheaf_isFlat_iff_stalkwise
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsFlat F ↔ IsStalkwiseFlatModule F := by
  constructor
  · intro h Ω _ _ geometricPoint
    letI := h
    exact flat_sheafFiber_of_isFlat F (Scheme.pointSmallEtale geometricPoint)
  · intro h
    constructor
    rw [exactFunctor_iff]
    apply (Functor.exact_tfae (tensorRight F)).out 1 3 |>.mp
    intro S hS
    apply (moduleShortComplex_exact_iff_stalk _).mpr
    intro Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
    letI : PreservesFiniteLimits (tensorRight (P.obj F)) :=
      (Module.Flat.iff_preservesFiniteLimits_tensorRight (P.obj F)).mp (h Ω geometricPoint)
    letI : PreservesFiniteColimits (tensorRight (P.obj F)) :=
      PreservesColimits.preservesFiniteColimits _
    exact ShortComplex.exact_of_iso
      (S.mapNatIso (Functor.Monoidal.commTensorRight P F))
      ((hS.map P).map (tensorRight (P.obj F)))

end Flat

section KFlat

open CategoryTheory.MonoidalCategory CategoryTheory.Limits ComplexShape

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
/-- Stalkwise K-flatness implies K-flatness of the fixed-coefficient sheaf
complex, by tensor/stalk compatibility and detection of acyclicity. -/
theorem moduleComplex_isKFlat_of_stalk
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (moduleStalkComplex geometricPoint K).IsKFlat) : K.IsKFlat := by
  intro M _ hM
  apply (moduleComplex_acyclic_iff_stalk _).mpr
  intro Ω _ _ geometricPoint j
  exact ((hK Ω geometricPoint (moduleStalkComplex_acyclic geometricPoint M hM)) j).of_iso
    (moduleTensorStalkComplexIso geometricPoint M K).symm

variable [∀ G₁ G₂ : GradedObject ℤ
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]

/-- A K-flat sheaf complex has K-flat geometric stalks. Constant sheaves lift
acyclic module test complexes and their fibers recover those test complexes. -/
theorem moduleStalkComplex_isKFlat {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.IsKFlat) : (moduleStalkComplex geometricPoint K).IsKFlat := by
  intro M _ hM
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
  letI : PreservesFiniteLimits C := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteColimits C := comp_preservesFiniteColimits _ _
  letI : C.Additive := exactFunctor_le_additiveFunctor _ _ _
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
  have hC : ((C.mapHomologicalComplex (up ℤ)).obj M).Acyclic := fun j ↦ (hM j).map C
  have hT := moduleStalkComplex_acyclic geometricPoint _ (hK hC)
  let e : moduleStalkComplex geometricPoint ((C.mapHomologicalComplex (up ℤ)).obj M) ≅ M :=
    (NatIso.mapHomologicalComplex
      ((Scheme.pointSmallEtale geometricPoint).constantSheafCompFiberIso (A := ModuleCat.{u} Λ))
      (up ℤ)).app M ≪≫ (Functor.mapHomologicalComplexIdIso _ (up ℤ)).app M
  let eT := moduleTensorStalkComplexIso geometricPoint
    ((C.mapHomologicalComplex (up ℤ)).obj M) K ≪≫
      tensorIso e (Iso.refl (moduleStalkComplex geometricPoint K))
  exact fun j ↦ (hT j).of_iso eT

/-- Geometric points detect K-flatness in the same fixed coefficient category
and universe as the original complex. -/
theorem moduleComplex_isKFlat_iff_stalk
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    K.IsKFlat ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (moduleStalkComplex geometricPoint K).IsKFlat :=
  ⟨fun h Ω _ _ geometricPoint ↦ moduleStalkComplex_isKFlat geometricPoint K h,
    moduleComplex_isKFlat_of_stalk K⟩

end KFlat

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme

open CategoryTheory.Limits

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- The geometric stalk of an étale sheaf of modules is its canonical site-point fiber
in the category of modules. -/
noncomputable def étaleModuleStalk (sbar : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ModuleCat.{u} Λ :=
  (GeometricPoint.toSmallEtalePoint sbar).presheafFiber.obj F.obj

/-- The underlying type of a geometric module stalk is equivalent to the geometric stalk
of the sheaf obtained by forgetting the module structure. -/
noncomputable def étaleModuleStalk_forget (sbar : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    [S.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget (ModuleCat.{u} Λ))] :
    (CategoryTheory.forget (ModuleCat.{u} Λ)).obj (étaleModuleStalk sbar F) ≃
      Scheme.Etale.stalk sbar
        ((sheafCompose S.smallEtaleTopology
            (CategoryTheory.forget (ModuleCat.{u} Λ))).obj F).obj :=
  (preservesColimitIso (CategoryTheory.forget (ModuleCat.{u} Λ))
      ((CategoryOfElements.π (GeometricPoint.toSmallEtalePoint sbar).fiber).op ⋙
        F.obj)).toEquiv

end AlgebraicGeometry.Scheme
