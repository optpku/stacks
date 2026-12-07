module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category

/-!
# Additive maps of Cartan--Eilenberg resolutions

This leaf equips maps between fixed Cartan--Eilenberg resolutions with the canonical additive
operations and equips bundled resolutions with their preadditive category structure.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

namespace Map

private instance flip_additive :
    (flipFunctor A (up ℤ) (up ℤ)).Additive where
  map_add := by
    intro X Y f g
    ext i j
    rfl

/-- The augmentation law for the zero map of two fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "augmentation compatibility of the zero map"]
theorem zero_augmentation_naturality :
    I.augmentation ≫
        ((flipFunctor A (up ℤ) (up ℤ)).map (0 : I.bicomplex ⟶ J.bicomplex)).f 0 =
      (0 : K ⟶ L).hom ≫ J.augmentation := by
  rw [show (flipFunctor A (up ℤ) (up ℤ)).map (0 : I.bicomplex ⟶ J.bicomplex) = 0 by
    ext i j
    rfl]
  change I.augmentation ≫ 0 = 0 ≫ J.augmentation
  simp

/-- The zero map of two fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "zero map of Cartan-Eilenberg resolutions"]
def zero : Map I J where
  base := 0
  hom := 0
  augmentation_naturality := zero_augmentation_naturality

/-- The augmentation law for the sum of two maps of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "augmentation compatibility of sums of maps"]
theorem add_augmentation_naturality (f g : Map I J) :
    I.augmentation ≫
        ((flipFunctor A (up ℤ) (up ℤ)).map (f.hom + g.hom)).f 0 =
      (f.base + g.base).hom ≫ J.augmentation := by
  rw [show (flipFunctor A (up ℤ) (up ℤ)).map (f.hom + g.hom) =
      (flipFunctor A (up ℤ) (up ℤ)).map f.hom +
        (flipFunctor A (up ℤ) (up ℤ)).map g.hom by
    ext i j
    rfl]
  change I.augmentation ≫
      (((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0 +
        ((flipFunctor A (up ℤ) (up ℤ)).map g.hom).f 0) =
    (f.base.hom + g.base.hom) ≫ J.augmentation
  calc
    _ = I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0 +
          I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map g.hom).f 0 :=
      Preadditive.comp_add _ _ _ _ _ _
    _ = _ := by
      rw [f.augmentation_naturality, g.augmentation_naturality]
      exact (Preadditive.add_comp _ _ _ _ _ _).symm

/-- The sum of two maps of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "addition of Cartan-Eilenberg resolution maps"]
def add (f g : Map I J) : Map I J where
  base := f.base + g.base
  hom := f.hom + g.hom
  augmentation_naturality := add_augmentation_naturality f g

/-- The augmentation law for the additive inverse of a map of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "augmentation compatibility of negated maps"]
theorem neg_augmentation_naturality (f : Map I J) :
    I.augmentation ≫
        ((flipFunctor A (up ℤ) (up ℤ)).map (-f.hom)).f 0 =
      (-f.base).hom ≫ J.augmentation := by
  rw [show (flipFunctor A (up ℤ) (up ℤ)).map (-f.hom) =
      -(flipFunctor A (up ℤ) (up ℤ)).map f.hom by
    ext i j
    rfl]
  change I.augmentation ≫
      (-((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0) =
    (-f.base.hom) ≫ J.augmentation
  calc
    _ = -(I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0) :=
      Preadditive.comp_neg _ _
    _ = _ := by
      rw [f.augmentation_naturality]
      exact (Preadditive.neg_comp _ _).symm

/-- The additive inverse of a map of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "negation of Cartan-Eilenberg resolution maps"]
def neg (f : Map I J) : Map I J where
  base := -f.base
  hom := -f.hom
  augmentation_naturality := neg_augmentation_naturality f

/-- The augmentation law for the difference of two maps of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "augmentation compatibility of differences of maps"]
theorem sub_augmentation_naturality (f g : Map I J) :
    I.augmentation ≫
        ((flipFunctor A (up ℤ) (up ℤ)).map (f.hom - g.hom)).f 0 =
      (f.base - g.base).hom ≫ J.augmentation := by
  rw [show (flipFunctor A (up ℤ) (up ℤ)).map (f.hom - g.hom) =
      (flipFunctor A (up ℤ) (up ℤ)).map f.hom -
        (flipFunctor A (up ℤ) (up ℤ)).map g.hom by
    ext i j
    rfl]
  change I.augmentation ≫
      (((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0 -
        ((flipFunctor A (up ℤ) (up ℤ)).map g.hom).f 0) =
    (f.base.hom - g.base.hom) ≫ J.augmentation
  calc
    _ = I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0 -
          I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map g.hom).f 0 :=
      Preadditive.comp_sub _ _ _
    _ = _ := by
      rw [f.augmentation_naturality, g.augmentation_naturality]
      exact (Preadditive.sub_comp _ _ _).symm

/-- The difference of two maps of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "subtraction of Cartan-Eilenberg resolution maps"]
def sub (f g : Map I J) : Map I J where
  base := f.base - g.base
  hom := f.hom - g.hom
  augmentation_naturality := sub_augmentation_naturality f g

/-- The augmentation law for natural-number multiples of resolution maps. -/
@[stacks 015J "augmentation compatibility of natural-number multiples"]
theorem nsmul_augmentation_naturality (n : ℕ) (f : Map I J) :
    I.augmentation ≫
        ((flipFunctor A (up ℤ) (up ℤ)).map (n • f.hom)).f 0 =
      (n • f.base).hom ≫ J.augmentation := by
  rw [show (flipFunctor A (up ℤ) (up ℤ)).map (n • f.hom) =
      n • (flipFunctor A (up ℤ) (up ℤ)).map f.hom by
    ext i j
    rfl]
  change I.augmentation ≫
      (n • ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0) =
    (n • f.base.hom) ≫ J.augmentation
  calc
    _ = n • (I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0) :=
      Preadditive.comp_nsmul _ _ _
    _ = _ := by
      rw [f.augmentation_naturality]
      exact (Preadditive.nsmul_comp _ _ _).symm

/-- The natural-number multiple of a map of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "natural-number multiples of Cartan-Eilenberg resolution maps"]
def nsmul (n : ℕ) (f : Map I J) : Map I J where
  base := n • f.base
  hom := n • f.hom
  augmentation_naturality := nsmul_augmentation_naturality n f

/-- The augmentation law for integer multiples of resolution maps. -/
@[stacks 015J "augmentation compatibility of integer multiples"]
theorem zsmul_augmentation_naturality (n : ℤ) (f : Map I J) :
    I.augmentation ≫
        ((flipFunctor A (up ℤ) (up ℤ)).map (n • f.hom)).f 0 =
      (n • f.base).hom ≫ J.augmentation := by
  rw [show (flipFunctor A (up ℤ) (up ℤ)).map (n • f.hom) =
      n • (flipFunctor A (up ℤ) (up ℤ)).map f.hom by
    ext i j
    rfl]
  change I.augmentation ≫
      (n • ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0) =
    (n • f.base.hom) ≫ J.augmentation
  calc
    _ = n • (I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f 0) :=
      Preadditive.comp_zsmul _ _ _
    _ = _ := by
      rw [f.augmentation_naturality]
      exact (Preadditive.zsmul_comp _ _ _).symm

/-- The integer multiple of a map of fixed Cartan--Eilenberg resolutions. -/
@[stacks 015J "integer multiples of Cartan-Eilenberg resolution maps"]
def zsmul (n : ℤ) (f : Map I J) : Map I J where
  base := n • f.base
  hom := n • f.hom
  augmentation_naturality := zsmul_augmentation_naturality n f

/-- The additive zero operation on Cartan--Eilenberg resolution maps. -/
instance : Zero (Map I J) := ⟨zero⟩

/-- The additive sum operation on Cartan--Eilenberg resolution maps. -/
instance : Add (Map I J) := ⟨add⟩

/-- The additive inverse operation on Cartan--Eilenberg resolution maps. -/
instance : Neg (Map I J) := ⟨neg⟩

/-- The additive difference operation on Cartan--Eilenberg resolution maps. -/
instance : Sub (Map I J) := ⟨sub⟩

/-- Natural-number scalar multiplication on Cartan--Eilenberg resolution maps. -/
instance : SMul ℕ (Map I J) := ⟨nsmul⟩

/-- Integer scalar multiplication on Cartan--Eilenberg resolution maps. -/
instance : SMul ℤ (Map I J) := ⟨zsmul⟩

/-- The base component of the zero map. -/
@[simp] theorem zero_base : (zero : Map I J).base = 0 := rfl

/-- The double-complex component of the zero map. -/
@[simp] theorem zero_hom : (zero : Map I J).hom = 0 := rfl

/-- The base component of a sum. -/
@[simp] theorem add_base (f g : Map I J) : (f + g).base = f.base + g.base := rfl

/-- The double-complex component of a sum. -/
@[simp] theorem add_hom (f g : Map I J) : (f + g).hom = f.hom + g.hom := rfl

/-- The base component of an additive inverse. -/
@[simp] theorem neg_base (f : Map I J) : (-f).base = -f.base := rfl

/-- The double-complex component of an additive inverse. -/
@[simp] theorem neg_hom (f : Map I J) : (-f).hom = -f.hom := rfl

/-- The base component of a difference. -/
@[simp] theorem sub_base (f g : Map I J) : (f - g).base = f.base - g.base := rfl

/-- The double-complex component of a difference. -/
@[simp] theorem sub_hom (f g : Map I J) : (f - g).hom = f.hom - g.hom := rfl

/-- The base component of a natural-number multiple. -/
@[simp] theorem nsmul_base (n : ℕ) (f : Map I J) : (n • f).base = n • f.base := rfl

/-- The double-complex component of a natural-number multiple. -/
@[simp] theorem nsmul_hom (n : ℕ) (f : Map I J) : (n • f).hom = n • f.hom := rfl

/-- The base component of an integer multiple. -/
@[simp] theorem zsmul_base (n : ℤ) (f : Map I J) : (n • f).base = n • f.base := rfl

/-- The double-complex component of an integer multiple. -/
@[simp] theorem zsmul_hom (n : ℤ) (f : Map I J) : (n • f).hom = n • f.hom := rfl

/-- Maps are determined by their two additive components. -/
theorem pair_injective :
    Function.Injective (fun f : Map I J => (f.base, f.hom)) :=
  by
    rintro ⟨f, h, hf⟩ ⟨g, k, hg⟩ hfg
    cases hfg
    rfl

/-- The componentwise zero law for resolution maps. -/
theorem pair_zero :
    (fun f : Map I J => (f.base, f.hom)) (0 : Map I J) = 0 := by
  rfl

/-- The componentwise addition law for resolution maps. -/
theorem pair_add (f g : Map I J) :
    (fun f : Map I J => (f.base, f.hom)) (f + g) =
      (fun f : Map I J => (f.base, f.hom)) f +
        (fun f : Map I J => (f.base, f.hom)) g := by
  rfl

/-- The componentwise negation law for resolution maps. -/
theorem pair_neg (f : Map I J) :
    (fun f : Map I J => (f.base, f.hom)) (-f) =
      -(fun f : Map I J => (f.base, f.hom)) f := by
  rfl

/-- The componentwise subtraction law for resolution maps. -/
theorem pair_sub (f g : Map I J) :
    (fun f : Map I J => (f.base, f.hom)) (f - g) =
      (fun f : Map I J => (f.base, f.hom)) f -
        (fun f : Map I J => (f.base, f.hom)) g := by
  rfl

/-- The componentwise natural-number scalar law for resolution maps. -/
theorem pair_nsmul (f : Map I J) (n : ℕ) :
    (fun f : Map I J => (f.base, f.hom)) (n • f) =
      n • (fun f : Map I J => (f.base, f.hom)) f := by
  rfl

/-- The componentwise integer scalar law for resolution maps. -/
theorem pair_zsmul (f : Map I J) (n : ℤ) :
    (fun f : Map I J => (f.base, f.hom)) (n • f) =
      n • (fun f : Map I J => (f.base, f.hom)) f := by
  rfl

/-- Cartan--Eilenberg resolution maps form an additive commutative group. -/
@[stacks 015J "additive group of Cartan-Eilenberg resolution maps"]
instance addCommGroup : AddCommGroup (Map I J) :=
  Function.Injective.addCommGroup (fun f : Map I J => (f.base, f.hom)) pair_injective
    pair_zero pair_add pair_neg pair_sub pair_nsmul pair_zsmul

/-- Left composition preserves addition of Cartan--Eilenberg resolution maps. -/
theorem add_comp (f g : Map I J) (h : Map J N) :
    (f + g).comp h = f.comp h + g.comp h := by
  apply pair_injective
  simp [Map.comp, Preadditive.add_comp]

/-- Right composition preserves addition of Cartan--Eilenberg resolution maps. -/
theorem comp_add (f : Map I J) (g h : Map J N) :
    f.comp (g + h) = f.comp g + f.comp h := by
  apply pair_injective
  simp [Map.comp, Preadditive.comp_add]

/-- Left composition preserves additive inverses of Cartan--Eilenberg resolution maps. -/
theorem neg_comp (f : Map I J) (h : Map J N) :
    (neg f).comp h = neg (f.comp h) := by
  apply pair_injective
  simp [neg, Map.comp, Preadditive.neg_comp]

/-- Right composition preserves additive inverses of Cartan--Eilenberg resolution maps. -/
theorem comp_neg (f : Map I J) (h : Map J N) :
    f.comp (neg h) = neg (f.comp h) := by
  apply pair_injective
  simp [neg, Map.comp, Preadditive.comp_neg]

/-- Left composition preserves subtraction of Cartan--Eilenberg resolution maps. -/
theorem sub_comp (f g : Map I J) (h : Map J N) :
    (sub f g).comp h = sub (f.comp h) (g.comp h) := by
  apply pair_injective
  simp [sub, Map.comp, Preadditive.sub_comp]

/-- Right composition preserves subtraction of Cartan--Eilenberg resolution maps. -/
theorem comp_sub (f : Map I J) (g h : Map J N) :
    f.comp (sub g h) = sub (f.comp g) (f.comp h) := by
  apply pair_injective
  simp [sub, Map.comp, Preadditive.comp_sub]

end Map

namespace Bundled

/-- The additive commutative group on a bundled resolution hom-set. -/
@[stacks 015J "additive hom-set of bundled Cartan-Eilenberg resolutions"]
instance homAddCommGroup (X Y : Bundled A) : AddCommGroup (X ⟶ Y) := Map.addCommGroup

/-- Composition on the left distributes over addition in bundled resolutions. -/
theorem add_comp {P Q R : Bundled A} (f f' : P ⟶ Q) (g : Q ⟶ R) :
    (f + f') ≫ g = f ≫ g + f' ≫ g := by
  exact Map.add_comp f f' g

/-- Composition on the right distributes over addition in bundled resolutions. -/
theorem comp_add {P Q R : Bundled A} (f : P ⟶ Q) (g g' : Q ⟶ R) :
    f ≫ (g + g') = f ≫ g + f ≫ g' := by
  exact Map.comp_add f g g'

/-- Bundled Cartan--Eilenberg resolutions form a preadditive category. -/
@[stacks 015J "preadditive category of Cartan-Eilenberg resolutions"]
instance preadditive : Preadditive (Bundled A) where
  homGroup := homAddCommGroup
  add_comp := fun _ _ _ f f' g => Bundled.add_comp f f' g
  comp_add := fun _ _ _ f g g' => Bundled.comp_add f g g'

/-- The source functor on bundled resolutions is additive. -/
@[stacks 015J "additive source functor of Cartan-Eilenberg resolutions"]
instance source_additive : (source A).Additive where
  map_add := by
    intro X Y f g
    rfl

/-- The resolving double-complex functor on bundled resolutions is additive. -/
@[stacks 015J "additive bicomplex functor of Cartan-Eilenberg resolutions"]
instance bicomplex_additive : (bicomplex A).Additive where
  map_add := by
    intro X Y f g
    rfl

/-- The source functor preserves zero morphisms. -/
theorem source_map_zero {X Y : Bundled A} :
    (source A).map (0 : X ⟶ Y) = 0 := by
  rfl

/-- The source functor preserves addition of morphisms. -/
theorem source_map_add {X Y : Bundled A} (f g : X ⟶ Y) :
    (source A).map (f + g) = (source A).map f + (source A).map g := by
  rfl

/-- The source functor preserves additive inverses. -/
theorem source_map_neg {X Y : Bundled A} (f : X ⟶ Y) :
    (source A).map (-f) = -(source A).map f := by
  rfl

/-- The source functor preserves subtraction. -/
theorem source_map_sub {X Y : Bundled A} (f g : X ⟶ Y) :
    (source A).map (f - g) = (source A).map f - (source A).map g := by
  rfl

/-- The source functor preserves natural-number scalar multiplication. -/
theorem source_map_nsmul {X Y : Bundled A} (n : ℕ) (f : X ⟶ Y) :
    (source A).map (n • f) = n • (source A).map f := by
  rfl

/-- The source functor preserves integer scalar multiplication. -/
theorem source_map_zsmul {X Y : Bundled A} (n : ℤ) (f : X ⟶ Y) :
    (source A).map (n • f) = n • (source A).map f := by
  rfl

/-- The resolving double-complex functor preserves zero morphisms. -/
theorem bicomplex_map_zero {X Y : Bundled A} :
    (bicomplex A).map (0 : X ⟶ Y) = 0 := by
  rfl

/-- The resolving double-complex functor preserves addition of morphisms. -/
theorem bicomplex_map_add {X Y : Bundled A} (f g : X ⟶ Y) :
    (bicomplex A).map (f + g) = (bicomplex A).map f + (bicomplex A).map g := by
  rfl

/-- The resolving double-complex functor preserves additive inverses. -/
theorem bicomplex_map_neg {X Y : Bundled A} (f : X ⟶ Y) :
    (bicomplex A).map (-f) = -(bicomplex A).map f := by
  rfl

/-- The resolving double-complex functor preserves subtraction. -/
theorem bicomplex_map_sub {X Y : Bundled A} (f g : X ⟶ Y) :
    (bicomplex A).map (f - g) = (bicomplex A).map f - (bicomplex A).map g := by
  rfl

/-- The resolving double-complex functor preserves natural-number scalar multiplication. -/
theorem bicomplex_map_nsmul {X Y : Bundled A} (n : ℕ) (f : X ⟶ Y) :
    (bicomplex A).map (n • f) = n • (bicomplex A).map f := by
  rfl

/-- The resolving double-complex functor preserves integer scalar multiplication. -/
theorem bicomplex_map_zsmul {X Y : Bundled A} (n : ℤ) (f : X ⟶ Y) :
    (bicomplex A).map (n • f) = n • (bicomplex A).map f := by
  rfl

end Bundled

end CochainComplex.CartanEilenbergResolution
