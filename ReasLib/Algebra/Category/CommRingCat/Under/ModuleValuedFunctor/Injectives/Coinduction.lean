module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category

@[expose] public section

open CategoryTheory Opposite

universe u v

noncomputable section

namespace ModuleValuedFunctor.Coinduction

variable {A : CommRingCat.{u}}

/-! The product below is indexed by all `D : Under A`, a type in universe `u + 1`.
The value universe therefore contains `u + 1`. No shrinking of this product, or
of the category of algebras, is assumed. -/

variable (J : ∀ D : Under A, ModuleCat.{max (u + 1) v} D.right)

/-- The coinduced module at `B`, with scalars acting through each arrow `B ⟶ D`. -/
def value (B : Under A) : ModuleCat.{max (u + 1) v} B.right :=
  ModuleCat.of B.right
    (∀ (D : Under A) (h : B ⟶ D), (ModuleCat.restrictScalars h.right.hom).obj (J D))

/-- Coinduction from a family of modules: transition maps precompose the arrow index. -/
def obj : bundled.{u, max (u + 1) v} A where
  obj := value J
  map {B B'} f := ModuleCat.ofHom
    (X := value J B)
    (Y := (ModuleCat.restrictScalars f.right.hom).obj (value J B'))
    { toFun := fun x D h ↦ x D (f ≫ h)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_id B x := by
    funext D h
    exact congrArg (x D) (Category.id_comp h)
  map_comp f g x := by
    funext D h
    exact congrArg (x D) (Category.assoc f g h).symm

/-- Projection at the identity arrow is the counit of coinduction. -/
def counit (D : Under A) : (obj J).obj D ⟶ J D :=
  ModuleCat.ofHom
    { toFun := fun x ↦ x D (𝟙 D)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- A family of component maps extends to a natural morphism into the coinduced object. -/
def lift (F : bundled.{u, max (u + 1) v} A) (φ : ∀ D, F.obj D ⟶ J D) :
    F ⟶ obj J where
  app B := ModuleCat.ofHom
    { toFun := fun x D h ↦ φ D (F.map h x)
      map_add' := by
        intro x y
        funext D h
        exact (congrArg (φ D) (map_add (F.map h).hom x y)).trans (map_add (φ D).hom _ _)
      map_smul' := by
        intro r x
        funext D h
        exact (congrArg (φ D) ((F.map h).hom.map_smul r x)).trans
          (map_smul (φ D).hom _ _) }
  naturality f x := by
    funext D h
    exact congrArg (φ D) (F.map_comp f h x)

@[simp] theorem lift_app_apply (F : bundled.{u, max (u + 1) v} A)
    (φ : ∀ D, F.obj D ⟶ J D) (B D : Under A) (h : B ⟶ D) (x : F.obj B) :
    (lift J F φ).app B x D h = φ D (F.map h x) := rfl

@[simp] theorem lift_counit (F : bundled.{u, max (u + 1) v} A)
    (φ : ∀ D, F.obj D ⟶ J D) (D : Under A) :
    (lift J F φ).app D ≫ counit J D = φ D := by
  ext x
  change φ D (F.map (𝟙 D) x) = φ D x
  rw [F.map_id]

/-- A morphism into a coinduced object is determined by its identity projections. -/
theorem hom_ext {F : bundled.{u, max (u + 1) v} A} {f g : F ⟶ obj J}
    (h : ∀ D, f.app D ≫ counit J D = g.app D ≫ counit J D) : f = g := by
  apply ModuleValuedFunctor.hom_ext
  intro B
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext D k
  have hf := congrArg (fun s ↦ s D (𝟙 D)) (f.naturality k x)
  have hg := congrArg (fun s ↦ s D (𝟙 D)) (g.naturality k x)
  have hh := congrArg (fun (s : F.obj D ⟶ J D) ↦ s (F.map k x)) (h D)
  change (f.app B x) D (k ≫ 𝟙 D) = (f.app D (F.map k x)) D (𝟙 D) at hf
  change (g.app B x) D (k ≫ 𝟙 D) = (g.app D (F.map k x)) D (𝟙 D) at hg
  rw [Category.comp_id] at hf hg
  exact hf.trans (hh.trans hg.symm)

/-- The universal property of coinduction, with both functions given explicitly. -/
def homEquiv (F : bundled.{u, max (u + 1) v} A) :
    (F ⟶ obj J) ≃ (∀ D, F.obj D ⟶ J D) where
  toFun f D := f.app D ≫ counit J D
  invFun := lift J F
  left_inv f := hom_ext J (fun D ↦
    lift_counit J F (fun E ↦ f.app E ≫ counit J E) D)
  right_inv φ := funext (fun D ↦ lift_counit J F φ D)

/-- Monomorphisms have injective components, through the explicit presheaf equivalence. -/
theorem component_injective {F G : bundled.{u, max (u + 1) v} A}
    (f : F ⟶ G) [Mono f] (D : Under A) : Function.Injective (f.app D) := by
  haveI : Mono ((presheafEquivalence A).functor.map f) := inferInstance
  exact PresheafOfModules.injective_of_mono
    ((presheafEquivalence A).functor.map f) (op (op D))

/-- Coinduction of a componentwise injective family is injective. -/
theorem injective [∀ D, Injective (J D)] : Injective (obj J) where
  factors {X Y} g f := by
    intro hf
    haveI (D : Under A) : Mono (f.app D) :=
      (ModuleCat.mono_iff_injective _).2 (component_injective f D)
    let φ (D : Under A) : Y.obj D ⟶ J D :=
      Injective.factorThru (g.app D ≫ counit J D) (f.app D)
    refine ⟨lift J Y φ, ?_⟩
    apply hom_ext J
    intro D
    change f.app D ≫ (lift J Y φ).app D ≫ counit J D = g.app D ≫ counit J D
    rw [lift_counit]
    exact Injective.comp_factorThru _ _

/-- The component injective modules come from mathlib's proved module provider. -/
noncomputable def componentInjectives (F : bundled.{u, max (u + 1) v} A)
    (D : Under A) : ModuleCat.{max (u + 1) v} D.right := Injective.under (F.obj D)

/-- The explicit embedding into the coinduction of component injective modules. -/
noncomputable def embedding (F : bundled.{u, max (u + 1) v} A) :
    F ⟶ obj (componentInjectives F) :=
  lift _ F (fun D ↦ Injective.ι (F.obj D))

@[simp] theorem embedding_app_apply (F : bundled.{u, max (u + 1) v} A)
    (B D : Under A) (h : B ⟶ D) (x : F.obj B) :
    (embedding F).app B x D h = Injective.ι (F.obj D) (F.map h x) := rfl

/-- The identity projection detects injectivity of the embedding. -/
theorem embedding_mono (F : bundled.{u, max (u + 1) v} A) : Mono (embedding F) where
  right_cancellation {G} g h w := by
    apply ModuleValuedFunctor.hom_ext
    intro D
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hw := congrArg
      (fun (k : G ⟶ obj (componentInjectives F)) ↦ (k.app D x) D (𝟙 D)) w
    change Injective.ι (F.obj D) (F.map (𝟙 D) (g.app D x)) =
      Injective.ι (F.obj D) (F.map (𝟙 D) (h.app D x)) at hw
    rw [F.map_id, F.map_id] at hw
    exact ((ModuleCat.mono_iff_injective (Injective.ι (F.obj D))).1 inferInstance) hw

/-- An actual injective presentation in the value universe containing the algebra index. -/
noncomputable def presentation (F : bundled.{u, max (u + 1) v} A) :
    InjectivePresentation F where
  J := obj (componentInjectives F)
  injective := by
    haveI (D : Under A) : Injective (componentInjectives F D) :=
      Injective.injective_under (F.obj D)
    exact injective _
  f := embedding F
  mono := embedding_mono F

/-- Enough injectives with the explicit size bound required by the product construction.
This makes no assertion about the original value universe `u`. -/
theorem enoughInjectives (A : CommRingCat.{u}) :
    EnoughInjectives (bundled.{u, max (u + 1) v} A) where
  presentation F := ⟨presentation F⟩

end ModuleValuedFunctor.Coinduction
