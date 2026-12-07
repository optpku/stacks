module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.FullyFaithful

/-!
# Equivalences induced by associated-module functors

The associated-module functors from quasi-coherent modules on a scheme to the
standard big and canonical small sites are equivalences.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule.bigFunctor

/-- The associated-module functor to any of the five big standard sites is an equivalence. -/
instance isEquivalence (τ : StandardTopology) (S : Scheme.{u}) :
    (bigFunctor τ S).IsEquivalence := sorry

end AlgebraicGeometry.Scheme.AssociatedModule.bigFunctor

namespace AlgebraicGeometry.Scheme.AssociatedModule.smallFunctor

/-- The associated-module functor to a small Zariski or small étale site is an equivalence. -/
instance isEquivalence (σ : SmallStandardTopology) (S : Scheme.{u}) :
    (smallFunctor σ S).IsEquivalence := sorry

end AlgebraicGeometry.Scheme.AssociatedModule.smallFunctor

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- The specified Hom comparison uses restriction to opens and the explicit unit. -/
def smallOpensHomMap (τ : SmallStandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory) :
    ((smallFunctor τ S).obj F ⟶ G) ⟶ ULift.{u + 1} (F ⟶ (smallOpens τ S).obj G) :=
  TypeCat.ofHom (fun f ↦ ULift.up (smallOpensUnit τ S F ≫ (smallOpens τ S).map f))

/-- D1 obligation: invertibility of the specified small-site Hom comparison.
Only the unique inverse on morphisms is extracted; objects are evaluated on opens. -/
theorem smallOpensHomMap_isIso (τ : SmallStandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory) :
    IsIso (smallOpensHomMap τ S F G) := sorry

/-- The canonical Hom comparison sends a small-site morphism to its opens
components, preceded by the specified restriction/pullback unit. `ULift` only
puts both Hom types in the same universe for the category of types. -/
def zariskiHomMap (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory) :
    ((smallFunctor .zariski S).obj F ⟶ G) ⟶ ULift.{u + 1} (F ⟶ (zariskiOpens S).obj G) :=
  TypeCat.ofHom (fun f ↦ ULift.up (zariskiOpensUnit S F ≫ (zariskiOpens S).map f))

/-- D1 obligation: the specified Hom comparison is invertible. Only its unique
inverse on morphisms is used; no object is chosen from essential surjectivity. -/
theorem zariskiHomMap_isIso (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory) :
    IsIso (zariskiHomMap S F G) := by
  change IsIso (smallOpensHomMap .zariski S F G)
  exact smallOpensHomMap_isIso .zariski S F G

/-- The Hom equivalence for the explicit opens realization. The inverse is the
unique inverse of the specified `zariskiHomMap` (D1). -/
def zariskiHomEquiv (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory) :
    ((smallFunctor .zariski S).obj F ⟶ G) ≃ (F ⟶ (zariskiOpens S).obj G) :=
  letI := zariskiHomMap_isIso S F G
  (asIso (zariskiHomMap S F G)).toEquiv.trans Equiv.ulift

/-- The forward Hom comparison has the specified componentwise formula. -/
theorem zariskiHomEquiv_apply (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory)
    (f : (smallFunctor .zariski S).obj F ⟶ G) :
    zariskiHomEquiv S F G f = zariskiOpensUnit S F ≫ (zariskiOpens S).map f := rfl

/-- The inverse Hom function recovers the original small-site morphism. -/
theorem zariskiHomEquiv_symm_apply_apply (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory)
    (f : (smallFunctor .zariski S).obj F ⟶ G) :
    (zariskiHomEquiv S F G).symm
      (zariskiOpensUnit S F ≫ (zariskiOpens S).map f) = f :=
  (zariskiHomEquiv S F G).symm_apply_apply f

/-- Applying the specified comparison to its inverse recovers the given opens morphism. -/
theorem zariskiHomEquiv_apply_symm_apply (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory)
    (f : F ⟶ (zariskiOpens S).obj G) :
    zariskiOpensUnit S F ≫
      (zariskiOpens S).map ((zariskiHomEquiv S F G).symm f) = f :=
  (zariskiHomEquiv S F G).apply_symm_apply f

/-- Naturality of the forward comparison in the source. -/
theorem zariskiHomEquiv_naturality_left (S : Scheme.{u}) {F F' : Scheme.QCoh S}
    (G : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory)
    (f : F' ⟶ F) (g : (smallFunctor .zariski S).obj F ⟶ G) :
    zariskiHomEquiv S F' G ((smallFunctor .zariski S).map f ≫ g) =
      f ≫ zariskiHomEquiv S F G g := by
  simp only [zariskiHomEquiv_apply, Functor.map_comp]
  rw [← Category.assoc, ← zariskiOpensUnit_naturality, Category.assoc]

/-- Naturality of the forward comparison in the target. -/
theorem zariskiHomEquiv_naturality_right (S : Scheme.{u}) (F : Scheme.QCoh S)
    {G G' : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory}
    (f : (smallFunctor .zariski S).obj F ⟶ G) (g : G ⟶ G') :
    zariskiHomEquiv S F G' (f ≫ g) =
      zariskiHomEquiv S F G f ≫ (zariskiOpens S).map g := by
  simp only [zariskiHomEquiv_apply, Functor.map_comp, Category.assoc]

/-- Association is left adjoint to the explicit opens realization. -/
def zariskiOpensAdjunction (S : Scheme.{u}) :
    smallFunctor .zariski S ⊣ zariskiOpens S :=
  Adjunction.mkOfHomEquiv
    { homEquiv := zariskiHomEquiv S
      homEquiv_naturality_left_symm := by
        intro F' F G f g
        apply (zariskiHomEquiv S F' G).injective
        rw [Equiv.apply_symm_apply, zariskiHomEquiv_naturality_left,
          Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {F G G'} f g ↦
        zariskiHomEquiv_naturality_right S F f g }

/-- Hom equivalence obtained by uniquely inverting the specified comparison (D1). -/
def smallOpensHomEquiv (τ : SmallStandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory) :
    ((smallFunctor τ S).obj F ⟶ G) ≃ (F ⟶ (smallOpens τ S).obj G) :=
  letI := smallOpensHomMap_isIso τ S F G
  (asIso (smallOpensHomMap τ S F G)).toEquiv.trans Equiv.ulift

/-- The forward comparison has the prescribed restriction formula. -/
theorem smallOpensHomEquiv_apply (τ : SmallStandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory)
    (f : (smallFunctor τ S).obj F ⟶ G) :
    smallOpensHomEquiv τ S F G f =
      smallOpensUnit τ S F ≫ (smallOpens τ S).map f := rfl

/-- Naturality of the forward Hom comparison in the source module. -/
theorem smallOpensHomEquiv_naturality_left (τ : SmallStandardTopology) (S : Scheme.{u})
    {F F' : Scheme.QCoh S}
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory)
    (f : F' ⟶ F) (g : (smallFunctor τ S).obj F ⟶ G) :
    smallOpensHomEquiv τ S F' G ((smallFunctor τ S).map f ≫ g) =
      f ≫ smallOpensHomEquiv τ S F G g := by
  simp only [smallOpensHomEquiv_apply, Functor.map_comp]
  rw [← Category.assoc, ← smallOpensUnit_naturality, Category.assoc]

/-- Naturality of the forward Hom comparison in the site module. -/
theorem smallOpensHomEquiv_naturality_right (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S)
    {G G' : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory}
    (f : (smallFunctor τ S).obj F ⟶ G) (g : G ⟶ G') :
    smallOpensHomEquiv τ S F G' (f ≫ g) =
      smallOpensHomEquiv τ S F G f ≫ (smallOpens τ S).map g := by
  simp only [smallOpensHomEquiv_apply, Functor.map_comp, Category.assoc]

/-- Association is left adjoint to explicit small-site realization. -/
def smallOpensAdjunction (τ : SmallStandardTopology) (S : Scheme.{u}) :
    smallFunctor τ S ⊣ smallOpens τ S :=
  Adjunction.mkOfHomEquiv
    { homEquiv := smallOpensHomEquiv τ S
      homEquiv_naturality_left_symm := by
        intro F' F G f g
        apply (smallOpensHomEquiv τ S F' G).injective
        rw [Equiv.apply_symm_apply, smallOpensHomEquiv_naturality_left,
          Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {F G G'} f g ↦
        smallOpensHomEquiv_naturality_right τ S F f g }

/-- D1: the specified adjunction unit is invertible, by the existing
association-equivalence theorem. This selects no realization object. -/
theorem smallOpensAdjunction_unit_isIso (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) : IsIso ((smallOpensAdjunction τ S).unit.app F) := by
  infer_instance

/-- D1: the specified adjunction counit is invertible, by the existing
association-equivalence theorem. Its inverse is unique. -/
theorem smallOpensAdjunction_counit_isIso (τ : SmallStandardTopology) (S : Scheme.{u})
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory) :
    IsIso ((smallOpensAdjunction τ S).counit.app G) := by
  infer_instance

/-- The association equivalence with its actual opens-evaluation inverse.
The unit and counit come from the specified Hom adjunction; their unique
inverses use the existing equivalence property (D1), never a choice of objects. -/
def smallOpensEquivalence (τ : SmallStandardTopology) (S : Scheme.{u}) :
    Scheme.QCoh S ≌
      (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory :=
  letI := smallOpensAdjunction_unit_isIso τ S
  letI := smallOpensAdjunction_counit_isIso τ S
  (smallOpensAdjunction τ S).toEquivalence

/-- The inverse functor is the specified opens realization, on objects and morphisms. -/
theorem smallOpensEquivalence_inverse (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (smallOpensEquivalence τ S).inverse = smallOpens τ S := rfl

/-- The equivalence unit is the specified restriction/pullback morphism. -/
theorem smallOpensEquivalence_unit_hom (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) :
    (smallOpensEquivalence τ S).unitIso.hom.app F = smallOpensUnit τ S F := by
  change smallOpensHomEquiv τ S F ((smallFunctor τ S).obj F) (𝟙 _) = _
  simp [smallOpensHomEquiv_apply]

/-- The counit is the inverse Hom comparison applied to the identity. -/
theorem smallOpensEquivalence_counit_hom (τ : SmallStandardTopology) (S : Scheme.{u})
    (G : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory) :
    (smallOpensEquivalence τ S).counitIso.hom.app G =
      (smallOpensHomEquiv τ S ((smallOpens τ S).obj G) G).symm (𝟙 _) := rfl


/-- The specified Hom comparison uses restriction to opens and the explicit unit. -/
def bigOpensHomMap (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory) :
    ((bigFunctor τ S).obj F ⟶ G) ⟶ ULift.{u + 1} (F ⟶ (bigOpens τ S).obj G) :=
  TypeCat.ofHom (fun f ↦ ULift.up (bigOpensUnit τ S F ≫ (bigOpens τ S).map f))

/-- D1 obligation: invertibility of the specified big-site Hom comparison.
Only the unique inverse on morphisms is extracted; objects are evaluated on opens. -/
theorem bigOpensHomMap_isIso (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory) :
    IsIso (bigOpensHomMap τ S F G) := sorry

/-- Hom equivalence obtained by uniquely inverting the specified comparison (D1). -/
def bigOpensHomEquiv (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory) :
    ((bigFunctor τ S).obj F ⟶ G) ≃ (F ⟶ (bigOpens τ S).obj G) :=
  letI := bigOpensHomMap_isIso τ S F G
  (asIso (bigOpensHomMap τ S F G)).toEquiv.trans Equiv.ulift

/-- The forward comparison has the prescribed restriction formula. -/
theorem bigOpensHomEquiv_apply (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory)
    (f : (bigFunctor τ S).obj F ⟶ G) :
    bigOpensHomEquiv τ S F G f =
      bigOpensUnit τ S F ≫ (bigOpens τ S).map f := rfl

/-- Naturality of the forward Hom comparison in the source module. -/
theorem bigOpensHomEquiv_naturality_left (τ : StandardTopology) (S : Scheme.{u})
    {F F' : Scheme.QCoh S}
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory)
    (f : F' ⟶ F) (g : (bigFunctor τ S).obj F ⟶ G) :
    bigOpensHomEquiv τ S F' G ((bigFunctor τ S).map f ≫ g) =
      f ≫ bigOpensHomEquiv τ S F G g := by
  simp only [bigOpensHomEquiv_apply, Functor.map_comp]
  rw [← Category.assoc, ← bigOpensUnit_naturality, Category.assoc]

/-- Naturality of the forward Hom comparison in the site module. -/
theorem bigOpensHomEquiv_naturality_right (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S)
    {G G' : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory}
    (f : (bigFunctor τ S).obj F ⟶ G) (g : G ⟶ G') :
    bigOpensHomEquiv τ S F G' (f ≫ g) =
      bigOpensHomEquiv τ S F G f ≫ (bigOpens τ S).map g := by
  simp only [bigOpensHomEquiv_apply, Functor.map_comp, Category.assoc]

/-- Association is left adjoint to explicit big-site realization. -/
def bigOpensAdjunction (τ : StandardTopology) (S : Scheme.{u}) :
    bigFunctor τ S ⊣ bigOpens τ S :=
  Adjunction.mkOfHomEquiv
    { homEquiv := bigOpensHomEquiv τ S
      homEquiv_naturality_left_symm := by
        intro F' F G f g
        apply (bigOpensHomEquiv τ S F' G).injective
        rw [Equiv.apply_symm_apply, bigOpensHomEquiv_naturality_left,
          Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {F G G'} f g ↦
        bigOpensHomEquiv_naturality_right τ S F f g }

/-- D1: the specified adjunction unit is invertible, by the existing
association-equivalence theorem. This selects no realization object. -/
theorem bigOpensAdjunction_unit_isIso (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) : IsIso ((bigOpensAdjunction τ S).unit.app F) := by
  infer_instance

/-- D1: the specified adjunction counit is invertible, by the existing
association-equivalence theorem. Its inverse is unique. -/
theorem bigOpensAdjunction_counit_isIso (τ : StandardTopology) (S : Scheme.{u})
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory) :
    IsIso ((bigOpensAdjunction τ S).counit.app G) := by
  infer_instance

/-- The association equivalence with its actual opens-evaluation inverse.
The unit and counit come from the specified Hom adjunction; their unique
inverses use the existing equivalence property (D1), never a choice of objects. -/
def bigOpensEquivalence (τ : StandardTopology) (S : Scheme.{u}) :
    Scheme.QCoh S ≌
      (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory :=
  letI := bigOpensAdjunction_unit_isIso τ S
  letI := bigOpensAdjunction_counit_isIso τ S
  (bigOpensAdjunction τ S).toEquivalence

/-- The inverse functor is the specified opens realization, on objects and morphisms. -/
theorem bigOpensEquivalence_inverse (τ : StandardTopology) (S : Scheme.{u}) :
    (bigOpensEquivalence τ S).inverse = bigOpens τ S := rfl

/-- The equivalence unit is the specified restriction/pullback morphism. -/
theorem bigOpensEquivalence_unit_hom (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) :
    (bigOpensEquivalence τ S).unitIso.hom.app F = bigOpensUnit τ S F := by
  change bigOpensHomEquiv τ S F ((bigFunctor τ S).obj F) (𝟙 _) = _
  simp [bigOpensHomEquiv_apply]

/-- The counit is the inverse Hom comparison applied to the identity. -/
theorem bigOpensEquivalence_counit_hom (τ : StandardTopology) (S : Scheme.{u})
    (G : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory) :
    (bigOpensEquivalence τ S).counitIso.hom.app G =
      (bigOpensHomEquiv τ S ((bigOpens τ S).obj G) G).symm (𝟙 _) := rfl


/-- The original Zariski adjunction upgraded with its specified opens inverse. -/
def zariskiOpensEquivalence (S : Scheme.{u}) :
    Scheme.QCoh S ≌
      (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)).FullSubcategory :=
  (zariskiOpensAdjunction S).toEquivalence

end AlgebraicGeometry.Scheme.AssociatedModule
