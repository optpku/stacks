module

public import ReasLib.AlgebraicGeometry.WeilCohomology.TateTensor
public import ReasLib.AlgebraicGeometry.ChowMotive.Factorization

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

noncomputable section

universe u v w x y z

namespace WeilCohomology.CorrespondenceRealization

open CategoryTheory CategoryTheory.Idempotents

variable {R : Type u} [Ring R]
variable {C : Type v} [Category.{w} C] {I : Type x}
variable (G : C ⥤ GradedObject I (ModuleCat.{y} R))

/-- The image of the realized projector in each degree. -/
def projectorImage (P : Karoubi C) (i : I) : Submodule R ((G.obj P.X) i) :=
  LinearMap.range ((G.map P.p) i).hom

/-- A projector acts as the identity on its image. -/
theorem projectorImage_fixed (P : Karoubi C) (i : I)
    (a : projectorImage G P i) : ((G.map P.p) i).hom a = a := by
  obtain ⟨b, hb⟩ := a.property
  have h := congrArg (fun f => (f i).hom b)
    ((G.map_comp P.p P.p).symm.trans (congrArg G.map P.idem))
  change ((G.map P.p) i).hom (((G.map P.p) i).hom b) =
    ((G.map P.p) i).hom b at h
  simpa only [hb] using h

/-- A Karoubi morphism restricts to the images of the projectors. -/
def projectorImageMap {P Q : Karoubi C} (f : P ⟶ Q) (i : I) :
    projectorImage G P i →ₗ[R] projectorImage G Q i where
  toFun a := ⟨((G.map f.f) i).hom a, by
    refine ⟨((G.map f.f) i).hom a, ?_⟩
    exact congrArg (fun g => (g i).hom (a : (G.obj P.X) i))
      ((G.map_comp f.f Q.p).symm.trans
        (congrArg G.map (Karoubi.comp_p f)))⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' r a := Subtype.ext (map_smul _ _ _)

/-- The restricted map has the original linear map as its underlying formula. -/
@[simp] theorem projectorImageMap_coe {P Q : Karoubi C} (f : P ⟶ Q)
    (i : I) (a : projectorImage G P i) :
    (projectorImageMap G f i a : (G.obj Q.X) i) = ((G.map f.f) i).hom a := rfl

/-- Extend a graded module valued functor by the actual images of its projectors. -/
def imageExtension : Karoubi C ⥤ GradedObject I (ModuleCat.{y} R) where
  obj P i := ModuleCat.of R (projectorImage G P i)
  map f i := ModuleCat.ofHom (projectorImageMap G f i)
  map_id P := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact projectorImage_fixed G P i a
  map_comp f g := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun h => (h i).hom (a : (G.obj _) i)) (G.map_comp f.f g.f)

/-- Include the image of a projector in the original graded module. -/
def imageInclusion (P : Karoubi C) : (imageExtension G).obj P ⟶ G.obj P.X :=
  fun i => ModuleCat.ofHom (projectorImage G P i).subtype

/-- The projector itself, with codomain its image. -/
def imageProjection (P : Karoubi C) : G.obj P.X ⟶ (imageExtension G).obj P :=
  fun i => ModuleCat.ofHom ((G.map P.p) i).hom.rangeRestrict

/-- Inclusion followed by projection is the identity on the projector image. -/
@[simp, reassoc] theorem imageInclusion_projection (P : Karoubi C) :
    imageInclusion G P ≫ imageProjection G P = 𝟙 _ := by
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact projectorImage_fixed G P i a

/-- Projection followed by inclusion is the original realized projector. -/
@[simp, reassoc] theorem imageProjection_inclusion (P : Karoubi C) :
    imageProjection G P ≫ imageInclusion G P = G.map P.p := rfl

/-- Restricting a Karoubi map commutes with the inclusions into the original modules. -/
@[reassoc] theorem imageInclusion_naturality {P Q : Karoubi C} (f : P ⟶ Q) :
    (imageExtension G).map f ≫ imageInclusion G Q =
      imageInclusion G P ≫ G.map f.f := rfl

/-- The projections also commute with every Karoubi morphism. -/
@[reassoc] theorem imageProjection_naturality {P Q : Karoubi C} (f : P ⟶ Q) :
    G.map f.f ≫ imageProjection G Q =
      imageProjection G P ≫ (imageExtension G).map f := by
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (congrArg (fun g => (g i).hom a)
    ((G.map_comp f.f Q.p).symm.trans (congrArg G.map (Karoubi.comp_p f)))).trans
      (congrArg (fun g => (g i).hom a)
        ((G.map_comp P.p f.f).symm.trans (congrArg G.map (Karoubi.p_comp f)))).symm

/-- On an identity projector, inclusion and projection give the original module. -/
def imageIdentityIso (X : C) :
    (imageExtension G).obj ((toKaroubi C).obj X) ≅ G.obj X where
  hom := imageInclusion G ((toKaroubi C).obj X)
  inv := imageProjection G ((toKaroubi C).obj X)
  hom_inv_id := imageInclusion_projection G _
  inv_hom_id := by
    funext i
    apply ModuleCat.hom_ext
    exact congrArg (fun h => (h i).hom) (G.map_id X)

/-- The explicit image extension restricts naturally to the original functor. -/
def imageExtensionComparison : (toKaroubi C) ⋙ imageExtension G ≅ G :=
  NatIso.ofComponents (imageIdentityIso G)
    (fun f => imageInclusion_naturality G ((toKaroubi C).map f))

/-- An additive realization remains additive after taking projector images.
In rational-linear categories mathlib then supplies rational linearity. -/
instance imageExtensionAdditive [Preadditive C] [G.Additive] :
    (imageExtension G).Additive where
  map_add := by
    intro P Q f g
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun h => (h i).hom a.val)
      (G.map_add (f := f.f) (g := g.f))

/-- Membership in the image is equivalently the fixed-point equation. -/
theorem mem_projectorImage_iff (P : Karoubi C) (i : I) (a : (G.obj P.X) i) :
    a ∈ projectorImage G P i ↔ ((G.map P.p) i).hom a = a := by
  constructor
  · intro ha
    exact projectorImage_fixed G P i ⟨a, ha⟩
  · intro ha
    exact ⟨a, ha⟩

/-- A natural transformation restricts degreewise to the projector images. -/
def imageExtensionMap {G H : C ⥤ GradedObject I (ModuleCat.{y} R)} (α : G ⟶ H) :
    imageExtension G ⟶ imageExtension H where
  app P i := ModuleCat.ofHom
    { toFun := fun a => ⟨((α.app P.X) i).hom a, by
        apply (mem_projectorImage_iff H P i _).mpr
        have h := congrArg (fun f => (f i).hom (a : (G.obj P.X) i))
          (α.naturality P.p)
        change ((α.app P.X) i).hom (((G.map P.p) i).hom a) =
          ((H.map P.p) i).hom (((α.app P.X) i).hom a) at h
        rw [projectorImage_fixed G P i a] at h
        exact h.symm⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun r a => Subtype.ext (map_smul _ _ _) }
  naturality {P Q} f := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun h => (h i).hom a.val) (α.naturality f.f)

/-- Restriction of a natural transformation retains its original linear formula. -/
@[simp] theorem imageExtensionMap_coe
    {G H : C ⥤ GradedObject I (ModuleCat.{y} R)} (α : G ⟶ H)
    (P : Karoubi C) (i : I) (a : projectorImage G P i) :
    (((imageExtensionMap α).app P i).hom a).val =
      ((α.app P.X) i).hom a := rfl

/-- Taking projector images is functorial also in the input realization. -/
def imageExtensionFunctor :
    (C ⥤ GradedObject I (ModuleCat.{y} R)) ⥤
      (Karoubi C ⥤ GradedObject I (ModuleCat.{y} R)) where
  obj := imageExtension
  map := imageExtensionMap
  map_id G := by
    ext P i a
    rfl
  map_comp α β := by
    ext P i a
    rfl

/-- A comparison of realizations induces the canonical comparison of their images.
Both directions are restrictions of the given comparison maps. -/
def imageExtensionIso {G H : C ⥤ GradedObject I (ModuleCat.{y} R)} (e : G ≅ H) :
    imageExtension G ≅ imageExtension H :=
  imageExtensionFunctor.mapIso e

/-- The image comparison commutes with the inclusions in the ambient modules. -/
@[reassoc] theorem imageExtensionMap_inclusion
    {G H : C ⥤ GradedObject I (ModuleCat.{y} R)} (α : G ⟶ H) (P : Karoubi C) :
    (imageExtensionMap α).app P ≫ imageInclusion H P =
      imageInclusion G P ≫ α.app P.X := rfl

/-- The restriction comparison is natural in the original realization. -/
theorem imageExtensionComparison_naturality
    {G H : C ⥤ GradedObject I (ModuleCat.{y} R)} (α : G ⟶ H) :
    Functor.whiskerLeft (toKaroubi C) (imageExtensionMap α) ≫
        (imageExtensionComparison H).hom =
      (imageExtensionComparison G).hom ≫ α := by
  rfl

/-- The inclusion is fixed by the realized projector. -/
@[reassoc (attr := simp)] theorem imageInclusion_projector (P : Karoubi C) :
    imageInclusion G P ≫ G.map P.p = imageInclusion G P := by
  rw [← imageProjection_inclusion G P, ← Category.assoc, imageInclusion_projection]
  simp

/-- The projection is fixed by the realized projector. -/
@[reassoc (attr := simp)] theorem projector_imageProjection (P : Karoubi C) :
    G.map P.p ≫ imageProjection G P = imageProjection G P := by
  rw [← imageProjection_inclusion G P, Category.assoc, imageInclusion_projection]
  simp

/-- Maps into a projector image are determined by their composites with inclusion. -/
theorem imageHom_ext (P : Karoubi C) {V : GradedObject I (ModuleCat.{y} R)}
    {f g : V ⟶ (imageExtension G).obj P}
    (h : f ≫ imageInclusion G P = g ≫ imageInclusion G P) : f = g := by
  have h' := congrArg (fun t => t ≫ imageProjection G P) h
  simpa only [Category.assoc, imageInclusion_projection, Category.comp_id] using h'

section Monoidal

open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory

variable [MonoidalCategory C]
variable [MonoidalCategory (GradedObject I (ModuleCat.{y} R))] [G.Monoidal]

/-- The unit comparison of the image extension uses the original unit comparison
and the explicit splitting of the identity projector. -/
def imageUnitIso :
    𝟙_ (GradedObject I (ModuleCat.{y} R)) ≅ (imageExtension G).obj (𝟙_ (Karoubi C)) :=
  Functor.Monoidal.εIso G ≪≫ (imageIdentityIso G (𝟙_ C)).symm

/-- The tensor comparison on images is the ambient tensor comparison restricted
by the canonical inclusions and projections. -/
def imageTensoratorHom (P Q : Karoubi C) :
    (imageExtension G).obj P ⊗ (imageExtension G).obj Q ⟶
      (imageExtension G).obj (P ⊗ Q) :=
  (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫
    Functor.LaxMonoidal.μ G P.X Q.X ≫ imageProjection G (P ⊗ Q)

/-- The reverse tensor comparison uses the ambient inverse and the same splittings. -/
def imageTensoratorInv (P Q : Karoubi C) :
    (imageExtension G).obj (P ⊗ Q) ⟶
      (imageExtension G).obj P ⊗ (imageExtension G).obj Q :=
  imageInclusion G (P ⊗ Q) ≫ Functor.OplaxMonoidal.δ G P.X Q.X ≫
    (imageProjection G P ⊗ₘ imageProjection G Q)

/-- The restricted tensor comparisons are mutually inverse on the tensor of images. -/
theorem imageTensorator_hom_inv_id (P Q : Karoubi C) :
    imageTensoratorHom G P Q ≫ imageTensoratorInv G P Q = 𝟙 _ := by
  simp only [imageTensoratorHom, imageTensoratorInv, Category.assoc]
  change (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫
    Functor.LaxMonoidal.μ G P.X Q.X ≫ G.map (P.p ⊗ₘ Q.p) ≫
      Functor.OplaxMonoidal.δ G P.X Q.X ≫
        (imageProjection G P ⊗ₘ imageProjection G Q) = _
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, imageInclusion_projector]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [tensorHom_comp_tensorHom, imageInclusion_projection, imageInclusion_projection,
    id_tensorHom_id]

/-- The restricted tensor comparisons are mutually inverse on the image of the tensor. -/
theorem imageTensorator_inv_hom_id (P Q : Karoubi C) :
    imageTensoratorInv G P Q ≫ imageTensoratorHom G P Q = 𝟙 _ := by
  simp only [imageTensoratorHom, imageTensoratorInv, Category.assoc,
    tensorHom_comp_tensorHom_assoc, imageProjection_inclusion]
  erw [Functor.OplaxMonoidal.δ_natural_assoc]
  change imageInclusion G (P ⊗ Q) ≫ G.map (P ⊗ Q).p ≫
    Functor.OplaxMonoidal.δ G P.X Q.X ≫ Functor.LaxMonoidal.μ G P.X Q.X ≫
      imageProjection G (P ⊗ Q) = _
  rw [imageInclusion_projector_assoc]
  erw [Functor.Monoidal.δ_μ_assoc]
  exact imageInclusion_projection G (P ⊗ Q)

/-- The tensor of the actual images is canonically the image of the tensor projector.
Both directions are explicit restrictions of the original monoidal comparison. -/
def imageTensoratorIso (P Q : Karoubi C) :
    (imageExtension G).obj P ⊗ (imageExtension G).obj Q ≅
      (imageExtension G).obj (P ⊗ Q) where
  hom := imageTensoratorHom G P Q
  inv := imageTensoratorInv G P Q
  hom_inv_id := imageTensorator_hom_inv_id G P Q
  inv_hom_id := imageTensorator_inv_hom_id G P Q

/-- The tensor comparison is the restriction of the ambient comparison. -/
@[reassoc] theorem imageTensoratorHom_inclusion (P Q : Karoubi C) :
    imageTensoratorHom G P Q ≫ imageInclusion G (P ⊗ Q) =
      (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫ Functor.LaxMonoidal.μ G P.X Q.X := by
  simp only [imageTensoratorHom, Category.assoc]
  change (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫
    Functor.LaxMonoidal.μ G P.X Q.X ≫ G.map (P.p ⊗ₘ Q.p) = _
  erw [← Functor.LaxMonoidal.μ_natural]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, imageInclusion_projector]

/-- The unit comparison is the restriction of the ambient unit comparison. -/
@[reassoc] theorem imageUnitIso_hom_inclusion :
    (imageUnitIso G).hom ≫ imageInclusion G (𝟙_ (Karoubi C)) =
      (Functor.Monoidal.εIso G).hom := by
  change Functor.LaxMonoidal.ε G ≫
    imageProjection G ((toKaroubi C).obj (𝟙_ C)) ≫
      imageInclusion G ((toKaroubi C).obj (𝟙_ C)) = _
  erw [imageProjection_inclusion]
  change Functor.LaxMonoidal.ε G ≫ G.map (𝟙 (𝟙_ C)) = _
  simp

/-- The tensor comparison is natural in both projector arguments. -/
@[reassoc] theorem imageTensoratorHom_naturality
    {P P' Q Q' : Karoubi C} (f : P ⟶ P') (g : Q ⟶ Q') :
    ((imageExtension G).map f ⊗ₘ (imageExtension G).map g) ≫ imageTensoratorHom G P' Q' =
      imageTensoratorHom G P Q ≫ (imageExtension G).map (f ⊗ₘ g) := by
  apply imageHom_ext G (P' ⊗ Q')
  simp only [Category.assoc, imageInclusion_naturality, imageTensoratorHom_inclusion_assoc,
    imageTensoratorHom_inclusion]
  change ((imageExtension G).map f ⊗ₘ (imageExtension G).map g) ≫
    (imageInclusion G P' ⊗ₘ imageInclusion G Q') ≫ Functor.LaxMonoidal.μ G P'.X Q'.X =
      (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫ Functor.LaxMonoidal.μ G P.X Q.X ≫
        G.map (f.f ⊗ₘ g.f)
  erw [← Functor.LaxMonoidal.μ_natural]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, imageInclusion_naturality]

/-- The explicit inverse tensor comparison is natural as well. -/
@[reassoc] theorem imageTensoratorInv_naturality
    {P P' Q Q' : Karoubi C} (f : P ⟶ P') (g : Q ⟶ Q') :
    (imageExtension G).map (f ⊗ₘ g) ≫ imageTensoratorInv G P' Q' =
      imageTensoratorInv G P Q ≫ ((imageExtension G).map f ⊗ₘ (imageExtension G).map g) := by
  apply (cancel_mono (imageTensoratorIso G P' Q').hom).mp
  change _ ≫ imageTensoratorHom G P' Q' = _ ≫ imageTensoratorHom G P' Q'
  simp only [Category.assoc, imageTensorator_inv_hom_id, Category.comp_id,
    imageTensoratorHom_naturality]
  rw [← Category.assoc, imageTensorator_inv_hom_id, Category.id_comp]

omit [MonoidalCategory C] [MonoidalCategory (GradedObject I (ModuleCat.{y} R))]
    [G.Monoidal] in
/-- Inclusion removes the projector sandwich from a compatible ambient map. -/
@[reassoc] theorem imageInclusion_projected (P Q : Karoubi C) (f : P.X ⟶ Q.X)
    (hf : P.p ≫ f = f ≫ Q.p) :
    imageInclusion G P ≫ G.map (P.p ≫ f ≫ Q.p) = imageInclusion G P ≫ G.map f := by
  rw [← hf, ← Category.assoc, P.idem, G.map_comp,
    ← Category.assoc, imageInclusion_projector]

set_option backward.isDefEq.respectTransparency false in
omit [MonoidalCategory (GradedObject I (ModuleCat.{y} R))] [G.Monoidal] in
/-- The associator on actual images is induced by the ambient associator. -/
@[reassoc] theorem imageInclusion_associator (P Q S : Karoubi C) :
    imageInclusion G ((P ⊗ Q) ⊗ S) ≫ G.map (α_ P Q S).hom.f =
      imageInclusion G ((P ⊗ Q) ⊗ S) ≫ G.map (α_ P.X Q.X S.X).hom :=
  imageInclusion_projected G ((P ⊗ Q) ⊗ S) (P ⊗ (Q ⊗ S))
    (α_ P.X Q.X S.X).hom (associator_naturality P.p Q.p S.p)

set_option backward.isDefEq.respectTransparency false in
omit [MonoidalCategory (GradedObject I (ModuleCat.{y} R))] [G.Monoidal] in
/-- The left unitor on actual images is induced by the ambient left unitor. -/
@[reassoc] theorem imageInclusion_leftUnitor (P : Karoubi C) :
    imageInclusion G (𝟙_ (Karoubi C) ⊗ P) ≫ G.map (λ_ P).hom.f =
      imageInclusion G (𝟙_ (Karoubi C) ⊗ P) ≫ G.map (λ_ P.X).hom :=
  imageInclusion_projected G (𝟙_ (Karoubi C) ⊗ P) P (λ_ P.X).hom (by
    change (𝟙 (𝟙_ C) ⊗ₘ P.p) ≫ (λ_ P.X).hom = (λ_ P.X).hom ≫ P.p
    simpa only [id_tensorHom] using leftUnitor_naturality P.p)

set_option backward.isDefEq.respectTransparency false in
omit [MonoidalCategory (GradedObject I (ModuleCat.{y} R))] [G.Monoidal] in
/-- The right unitor on actual images is induced by the ambient right unitor. -/
@[reassoc] theorem imageInclusion_rightUnitor (P : Karoubi C) :
    imageInclusion G (P ⊗ 𝟙_ (Karoubi C)) ≫ G.map (ρ_ P).hom.f =
      imageInclusion G (P ⊗ 𝟙_ (Karoubi C)) ≫ G.map (ρ_ P.X).hom :=
  imageInclusion_projected G (P ⊗ 𝟙_ (Karoubi C)) P (ρ_ P.X).hom (by
    change (P.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ P.X).hom = (ρ_ P.X).hom ≫ P.p
    simpa only [tensorHom_id] using rightUnitor_naturality P.p)

/-- Associativity of the restricted tensor comparison. -/
theorem imageTensoratorHom_associativity (P Q S : Karoubi C) :
    (imageTensoratorHom G P Q ⊗ₘ 𝟙 _) ≫ imageTensoratorHom G (P ⊗ Q) S ≫
        (imageExtension G).map (α_ P Q S).hom =
      (α_ ((imageExtension G).obj P) ((imageExtension G).obj Q)
        ((imageExtension G).obj S)).hom ≫
        (𝟙 _ ⊗ₘ imageTensoratorHom G Q S) ≫ imageTensoratorHom G P (Q ⊗ S) := by
  apply imageHom_ext G (P ⊗ (Q ⊗ S))
  simp only [Category.assoc, imageInclusion_naturality]
  erw [imageInclusion_associator]
  erw [imageTensoratorHom_inclusion_assoc, imageTensoratorHom_inclusion]
  change (imageTensoratorHom G P Q ⊗ₘ 𝟙 _) ≫
      (imageInclusion G (P ⊗ Q) ⊗ₘ imageInclusion G S) ≫
      Functor.LaxMonoidal.μ G (P.X ⊗ Q.X) S.X ≫ G.map (α_ P.X Q.X S.X).hom =
    (α_ ((imageExtension G).obj P) ((imageExtension G).obj Q)
      ((imageExtension G).obj S)).hom ≫
      (𝟙 _ ⊗ₘ imageTensoratorHom G Q S) ≫
      (imageInclusion G P ⊗ₘ imageInclusion G (Q ⊗ S)) ≫
      Functor.LaxMonoidal.μ G P.X (Q.X ⊗ S.X)
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp,
    imageTensoratorHom_inclusion]
  change (((imageInclusion G P ⊗ₘ imageInclusion G Q) ≫
      Functor.LaxMonoidal.μ G P.X Q.X) ⊗ₘ imageInclusion G S) ≫
      Functor.LaxMonoidal.μ G (P.X ⊗ Q.X) S.X ≫ G.map (α_ P.X Q.X S.X).hom =
    (α_ ((imageExtension G).obj P) ((imageExtension G).obj Q)
      ((imageExtension G).obj S)).hom ≫
      (imageInclusion G P ⊗ₘ ((imageInclusion G Q ⊗ₘ imageInclusion G S) ≫
        Functor.LaxMonoidal.μ G Q.X S.X)) ≫
      Functor.LaxMonoidal.μ G P.X (Q.X ⊗ S.X)
  rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.associativity]
  rw [← associator_naturality_assoc]

/-- The restricted unit and tensor comparison satisfy left unitality. -/
theorem imageTensoratorHom_left_unitality (P : Karoubi C) :
    (λ_ ((imageExtension G).obj P)).hom =
      ((imageUnitIso G).hom ⊗ₘ 𝟙 _) ≫ imageTensoratorHom G (𝟙_ (Karoubi C)) P ≫
        (imageExtension G).map (λ_ P).hom := by
  apply imageHom_ext G P
  simp only [Category.assoc, imageInclusion_naturality]
  rw [imageInclusion_leftUnitor]
  erw [imageTensoratorHom_inclusion_assoc]
  change _ = ((imageUnitIso G).hom ⊗ₘ 𝟙 _) ≫
    (imageInclusion G (𝟙_ (Karoubi C)) ⊗ₘ imageInclusion G P) ≫
    Functor.LaxMonoidal.μ G (𝟙_ C) P.X ≫ G.map (λ_ P.X).hom
  rw [tensorHom_comp_tensorHom_assoc, imageUnitIso_hom_inclusion, Category.id_comp]
  change _ = (Functor.LaxMonoidal.ε G ⊗ₘ imageInclusion G P) ≫
    Functor.LaxMonoidal.μ G (𝟙_ C) P.X ≫ G.map (λ_ P.X).hom
  simpa only [Category.assoc] using
    (leftUnitor_naturality (imageInclusion G P)).symm.trans
      (Functor.LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom G
        (imageInclusion G P))

/-- The restricted unit and tensor comparison satisfy right unitality. -/
theorem imageTensoratorHom_right_unitality (P : Karoubi C) :
    (ρ_ ((imageExtension G).obj P)).hom =
      (𝟙 _ ⊗ₘ (imageUnitIso G).hom) ≫ imageTensoratorHom G P (𝟙_ (Karoubi C)) ≫
        (imageExtension G).map (ρ_ P).hom := by
  apply imageHom_ext G P
  simp only [Category.assoc, imageInclusion_naturality]
  rw [imageInclusion_rightUnitor]
  erw [imageTensoratorHom_inclusion_assoc]
  change _ = (𝟙 _ ⊗ₘ (imageUnitIso G).hom) ≫
    (imageInclusion G P ⊗ₘ imageInclusion G (𝟙_ (Karoubi C))) ≫
    Functor.LaxMonoidal.μ G P.X (𝟙_ C) ≫ G.map (ρ_ P.X).hom
  rw [tensorHom_comp_tensorHom_assoc, imageUnitIso_hom_inclusion, Category.id_comp]
  change _ = (imageInclusion G P ⊗ₘ Functor.LaxMonoidal.ε G) ≫
    Functor.LaxMonoidal.μ G P.X (𝟙_ C) ≫ G.map (ρ_ P.X).hom
  simpa only [Category.assoc] using
    (rightUnitor_naturality (imageInclusion G P)).symm.trans
      (Functor.LaxMonoidal.whiskerRight_tensorUnit_comp_rightUnitor_hom G
        (imageInclusion G P))

set_option backward.isDefEq.respectTransparency false in
/-- Taking the actual images of projectors preserves a strong monoidal realization.
The inverse unit and tensor maps are the explicit maps of `imageUnitIso` and
`imageTensoratorIso`; no inverse is extracted from an existence theorem. -/
instance imageExtensionMonoidal : (imageExtension G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := imageUnitIso G
      μIso := imageTensoratorIso G
      μIso_hom_natural_left := fun f Q => by
        have h := imageTensoratorHom_naturality G f (𝟙 Q)
        rw [(imageExtension G).map_id, tensorHom_id, tensorHom_id] at h
        exact h
      μIso_hom_natural_right := fun P f => by
        have h := imageTensoratorHom_naturality G (𝟙 P) f
        rw [(imageExtension G).map_id, id_tensorHom, id_tensorHom] at h
        exact h
      associativity := fun P Q S => by
        simpa only [tensorHom_id, id_tensorHom, imageTensoratorIso] using
          imageTensoratorHom_associativity G P Q S
      left_unitality := fun P => by
        simpa only [tensorHom_id, imageTensoratorIso] using imageTensoratorHom_left_unitality G P
      right_unitality := fun P => by
        simpa only [id_tensorHom, imageTensoratorIso] using imageTensoratorHom_right_unitality G P }

/-- The unit of the strong monoidal extension is its explicit restricted unit. -/
@[simp] theorem imageExtension_ε :
    Functor.LaxMonoidal.ε (imageExtension G) = (imageUnitIso G).hom := rfl

/-- The tensorator of the strong monoidal extension is its explicit restricted tensorator. -/
@[simp] theorem imageExtension_μ (P Q : Karoubi C) :
    Functor.LaxMonoidal.μ (imageExtension G) P Q = imageTensoratorHom G P Q := rfl

/-- The inverse unit of the extension is the original inverse followed by inclusion. -/
@[simp] theorem imageExtension_η :
    Functor.OplaxMonoidal.η (imageExtension G) = (imageUnitIso G).inv := rfl

/-- The inverse tensorator is the explicit reverse restriction. -/
@[simp] theorem imageExtension_δ (P Q : Karoubi C) :
    Functor.OplaxMonoidal.δ (imageExtension G) P Q = imageTensoratorInv G P Q := rfl

/-- A monoidal natural transformation remains monoidal after restriction to
actual projector images. -/
instance imageExtensionMapIsMonoidal
    {H : C ⥤ GradedObject I (ModuleCat.{y} R)} [H.Monoidal]
    (α : G ⟶ H) [NatTrans.IsMonoidal α] :
    NatTrans.IsMonoidal (imageExtensionMap α) where
  unit := by
    apply imageHom_ext H (𝟙_ (Karoubi C))
    simp only [imageExtension_ε, Category.assoc, imageExtensionMap_inclusion,
      imageUnitIso_hom_inclusion, imageUnitIso_hom_inclusion_assoc]
    exact NatTrans.IsMonoidal.unit (τ := α)
  tensor P Q := by
    apply imageHom_ext H (P ⊗ Q)
    simp only [imageExtension_μ, Category.assoc, imageExtensionMap_inclusion,
      imageTensoratorHom_inclusion, imageTensoratorHom_inclusion_assoc]
    change (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫
        Functor.LaxMonoidal.μ G P.X Q.X ≫ α.app (P.X ⊗ Q.X) =
      ((imageExtensionMap α).app P ⊗ₘ (imageExtensionMap α).app Q) ≫
        (imageInclusion H P ⊗ₘ imageInclusion H Q) ≫ Functor.LaxMonoidal.μ H P.X Q.X
    rw [NatTrans.IsMonoidal.tensor]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, imageExtensionMap_inclusion]

variable [SymmetricCategory C]
variable [BraidedCategory (GradedObject I (ModuleCat.{y} R))]

omit [MonoidalCategory (GradedObject I (ModuleCat.{y} R))] [G.Monoidal]
    [BraidedCategory (GradedObject I (ModuleCat.{y} R))] in
/-- After inclusion, the projected braiding is the ambient braiding. -/
theorem imageInclusion_braiding (P Q : Karoubi C) :
    imageInclusion G (P ⊗ Q) ≫ G.map (β_ P Q).hom.f =
      imageInclusion G (P ⊗ Q) ≫ G.map (β_ P.X Q.X).hom := by
  change imageInclusion G (P ⊗ Q) ≫
    G.map ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)) = _
  erw [← BraidedCategory.braiding_naturality P.p Q.p]
  erw [← Category.assoc, tensorHom_comp_tensorHom, P.idem, Q.idem, G.map_comp,
    ← Category.assoc]
  change (imageInclusion G (P ⊗ Q) ≫ G.map (P ⊗ Q).p) ≫
    G.map (β_ P.X Q.X).hom = _
  rw [imageInclusion_projector]

/-- The explicit tensor comparison inherits the original braided compatibility. -/
theorem imageTensoratorHom_braiding
    (hG : ∀ X Y : C,
      Functor.LaxMonoidal.μ G X Y ≫ G.map (β_ X Y).hom =
        (β_ (G.obj X) (G.obj Y)).hom ≫ Functor.LaxMonoidal.μ G Y X)
    (P Q : Karoubi C) :
    imageTensoratorHom G P Q ≫ (imageExtension G).map (β_ P Q).hom =
      (β_ ((imageExtension G).obj P) ((imageExtension G).obj Q)).hom ≫
        imageTensoratorHom G Q P := by
  apply imageHom_ext G (Q ⊗ P)
  simp only [Category.assoc, imageInclusion_naturality, imageTensoratorHom_inclusion]
  erw [imageInclusion_braiding]
  erw [← Category.assoc, imageTensoratorHom_inclusion]
  erw [Category.assoc, hG P.X Q.X]
  change (imageInclusion G P ⊗ₘ imageInclusion G Q) ≫
    (β_ (G.obj P.X) (G.obj Q.X)).hom ≫ Functor.LaxMonoidal.μ G Q.X P.X =
      (β_ ((imageExtension G).obj P) ((imageExtension G).obj Q)).hom ≫
        (imageInclusion G Q ⊗ₘ imageInclusion G P) ≫ Functor.LaxMonoidal.μ G Q.X P.X
  simpa only [Category.assoc] using
    congrArg (fun t => t ≫ Functor.LaxMonoidal.μ G Q.X P.X)
      (BraidedCategory.braiding_naturality (imageInclusion G P) (imageInclusion G Q))


end Monoidal

/-- A strong braided realization extends to actual projector images with the
explicit unit and tensor comparisons above. -/
instance imageExtensionBraided [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalCategory (GradedObject I (ModuleCat.{y} R))]
    [BraidedCategory (GradedObject I (ModuleCat.{y} R))] [G.Braided] :
    (imageExtension G).Braided where
  toMonoidal := imageExtensionMonoidal G
  braided := imageTensoratorHom_braiding G (Functor.LaxBraided.braided (F := G))


section Koszul
variable [MonoidalCategory C] [SymmetricCategory C]
open CategoryTheory.GradedObject.Monoidal
variable {A : Type u} [CommRing A]
variable (H : C ⥤ GradedObject ℤ (ModuleCat A)) [H.Monoidal]

/-- Taking projector images preserves the explicit Koszul compatibility equation. -/
theorem imageTensoratorHom_koszul
    (hH : ∀ X Y : C,
      Functor.LaxMonoidal.μ H X Y ≫ H.map (β_ X Y).hom =
        koszulBraidingHom (H.obj X) (H.obj Y) ≫ Functor.LaxMonoidal.μ H Y X)
    (P Q : Karoubi C) :
    imageTensoratorHom H P Q ≫ (imageExtension H).map (β_ P Q).hom =
      koszulBraidingHom ((imageExtension H).obj P) ((imageExtension H).obj Q) ≫
        imageTensoratorHom H Q P := by
  letI : BraidedCategory (GradedObject ℤ (ModuleCat A)) :=
    (koszulSymmetricCategory (R := A)).toBraidedCategory
  exact imageTensoratorHom_braiding H hH P Q
end Koszul


section TateStage

variable {k : Type z} [Field k]
variable (F₀ : Correspondence.Category k ⥤ GradedObject I (ModuleCat.{y} R))

/-- The image comparison induced by the canonical one-step Lefschetz comparison.
This is obtained by mapping the explicit isomorphism, so its inverse is the
functorial image of that same canonical inverse. -/
def raiseTwistImageIso (s : ℤ)
    (M : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 ≤ s) (hRaise : (ChowMotive.raiseTwist M).X.2 ≤ s) :
    (imageExtension F₀).obj
        (ChowMotive.TateStage.effective
          (ChowMotive.TateStage.representative (ChowMotive.raiseTwist M) s)) ≅
      (imageExtension F₀).obj
        (ChowMotive.TateStage.effective
          (ChowMotive.TateStage.representative M s)) :=
  (imageExtension F₀).mapIso
    (ChowMotive.TateStage.raiseStageIso M s hM hRaise)

@[reassoc] theorem raiseTwistImageIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s)
    (hRaiseM : (ChowMotive.raiseTwist M).X.2 ≤ s)
    (hRaiseN : (ChowMotive.raiseTwist N).X.2 ≤ s) :
    (imageExtension F₀).map
        (ChowMotive.TateStage.effectiveHom
          ((ChowMotive.TateStage.representative_index
            (ChowMotive.raiseTwist M) s hRaiseM).trans
            (ChowMotive.TateStage.representative_index
              (ChowMotive.raiseTwist N) s hRaiseN).symm)
          (ChowMotive.TateStage.map (ChowMotive.TateStage.raiseMap f) s)) ≫
        (raiseTwistImageIso F₀ s N hN hRaiseN).hom =
      (raiseTwistImageIso F₀ s M hM hRaiseM).hom ≫
        (imageExtension F₀).map
          (ChowMotive.TateStage.effectiveHom
            ((ChowMotive.TateStage.representative_index M s hM).trans
              (ChowMotive.TateStage.representative_index N s hN).symm)
            (ChowMotive.TateStage.map f s)) := by
  change (imageExtension F₀).map _ ≫ (imageExtension F₀).map _ =
    (imageExtension F₀).map _ ≫ (imageExtension F₀).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (imageExtension F₀).map
  apply Karoubi.hom_ext
  exact ChowMotive.TateStage.degreeZeroMap_raiseMap_naturality f s hM hN hRaiseM hRaiseN

/-- The iterated image comparison, with the same canonical normalization at
every stage. -/
def raiseTwistIterateImageIso (s : ℤ)
    (M : Karoubi (Correspondence.GradedCategory k)) (n : ℕ)
    (hM : M.X.2 ≤ s)
    (hRaise : (ChowMotive.raiseTwistIterate M n).X.2 ≤ s) :
    (imageExtension F₀).obj
        (ChowMotive.TateStage.effective
          (ChowMotive.TateStage.representative
            (ChowMotive.raiseTwistIterate M n) s)) ≅
      (imageExtension F₀).obj
        (ChowMotive.TateStage.effective
          (ChowMotive.TateStage.representative M s)) :=
  (imageExtension F₀).mapIso
    (ChowMotive.TateStage.effectiveIso
      ((ChowMotive.TateStage.representative_index
        (ChowMotive.raiseTwistIterate M n) s hRaise).trans
        (ChowMotive.TateStage.representative_index M s hM).symm)
      (ChowMotive.TateStage.comparison (ChowMotive.raiseTwistIterate M n) s ≪≫
        ChowMotive.raiseTwistIterateIso M n ≪≫
          (ChowMotive.TateStage.comparison M s).symm))

@[reassoc] theorem raiseTwistIterateImageIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (n : ℕ) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s)
    (hRaiseM : (ChowMotive.raiseTwistIterate M n).X.2 ≤ s)
    (hRaiseN : (ChowMotive.raiseTwistIterate N n).X.2 ≤ s) :
    (imageExtension F₀).map
        (ChowMotive.TateStage.effectiveHom
          ((ChowMotive.TateStage.representative_index
            (ChowMotive.raiseTwistIterate M n) s hRaiseM).trans
            (ChowMotive.TateStage.representative_index
              (ChowMotive.raiseTwistIterate N n) s hRaiseN).symm)
          (ChowMotive.TateStage.map
            (ChowMotive.TateStage.raiseIterateMap f n) s)) ≫
        (raiseTwistIterateImageIso F₀ s N n hN hRaiseN).hom =
      (raiseTwistIterateImageIso F₀ s M n hM hRaiseM).hom ≫
        (imageExtension F₀).map
          (ChowMotive.TateStage.effectiveHom
            ((ChowMotive.TateStage.representative_index M s hM).trans
              (ChowMotive.TateStage.representative_index N s hN).symm)
            (ChowMotive.TateStage.map f s)) := by
  change (imageExtension F₀).map _ ≫ (imageExtension F₀).map _ =
    (imageExtension F₀).map _ ≫ (imageExtension F₀).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (imageExtension F₀).map
  apply Karoubi.hom_ext
  exact ChowMotive.TateStage.degreeZeroMap_raiseIterateMap_naturality
    f s n hM hN hRaiseM hRaiseN

/-- The one-step image comparison acts by the specified degree-zero
correspondence on the actual projector images. -/
@[simp] theorem raiseTwistImageIso_hom_coe (s : ℤ)
    (M : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 ≤ s) (hRaise : (ChowMotive.raiseTwist M).X.2 ≤ s)
    (i : I) (a : (imageExtension F₀).obj
      (ChowMotive.TateStage.effective
        (ChowMotive.TateStage.representative (ChowMotive.raiseTwist M) s)) i) :
    (((raiseTwistImageIso F₀ s M hM hRaise).hom i).hom a).val =
      ((F₀.map (ChowMotive.TateStage.degreeZeroMap
        (ChowMotive.raiseTwistIso M).hom s hRaise hM)) i).hom a.val := rfl

/-- The iterated comparison has the same degree-zero computation rule. -/
@[simp] theorem raiseTwistIterateImageIso_hom_coe (s : ℤ)
    (M : Karoubi (Correspondence.GradedCategory k)) (n : ℕ)
    (hM : M.X.2 ≤ s) (hRaise : (ChowMotive.raiseTwistIterate M n).X.2 ≤ s)
    (i : I) (a : (imageExtension F₀).obj
      (ChowMotive.TateStage.effective
        (ChowMotive.TateStage.representative (ChowMotive.raiseTwistIterate M n) s)) i) :
    (((raiseTwistIterateImageIso F₀ s M n hM hRaise).hom i).hom a).val =
      ((F₀.map (ChowMotive.TateStage.degreeZeroMap
        (ChowMotive.raiseTwistIterateIso M n).hom s hRaise hM)) i).hom a.val := rfl

/-- With no Lefschetz factors, the normalized image comparison is the identity. -/
@[simp] theorem raiseTwistIterateImageIso_zero (s : ℤ)
    (M : Karoubi (Correspondence.GradedCategory k)) (hM : M.X.2 ≤ s) :
    raiseTwistIterateImageIso F₀ s M 0 hM hM = Iso.refl _ := by
  apply Iso.ext
  change (imageExtension F₀).map
    (ChowMotive.TateStage.effectiveHom _
      ((ChowMotive.TateStage.comparison M s).hom ≫ 𝟙 M ≫
        (ChowMotive.TateStage.comparison M s).inv)) = 𝟙 _
  simp

/-- Normalization commutes with composing the last one-step comparison and
the preceding iterated comparison at the same admissible stage. -/
theorem raiseTwistIterateImageIso_succ (s : ℤ)
    (M : Karoubi (Correspondence.GradedCategory k)) (n : ℕ)
    (hM : M.X.2 ≤ s) (hIter : (ChowMotive.raiseTwistIterate M n).X.2 ≤ s)
    (hSucc : (ChowMotive.raiseTwistIterate M (n + 1)).X.2 ≤ s) :
    raiseTwistImageIso F₀ s (ChowMotive.raiseTwistIterate M n) hIter hSucc ≪≫
        raiseTwistIterateImageIso F₀ s M n hM hIter =
      raiseTwistIterateImageIso F₀ s M (n + 1) hM hSucc := by
  apply Iso.ext
  change (imageExtension F₀).map _ ≫ (imageExtension F₀).map _ =
    (imageExtension F₀).map _
  rw [← Functor.map_comp]
  apply congrArg (imageExtension F₀).map
  apply Karoubi.hom_ext
  exact (ChowMotive.TateStage.degreeZeroMap_comp
    (ChowMotive.raiseTwistIso (ChowMotive.raiseTwistIterate M n)).hom
    (ChowMotive.raiseTwistIterateIso M n).hom s hSucc hIter hM).symm

/-- Realize motives at one admissible common Tate stage using only the input
functor on degree-zero correspondences and actual linear images.  Comparing
these values at different stages additionally requires the Tate-line tensor
comparisons; this construction alone does not supply a global Tate extension. -/
def stageRealization (s : ℤ) :
    (ChowMotive.TateStage.below (k := k) s).FullSubcategory ⥤
      GradedObject I (ModuleCat.{y} R) :=
  ChowMotive.TateStage.effectiveFunctor s ⋙ imageExtension F₀

/-- At a fixed stage the realized object is precisely the range of the
realized, degree-zero Lefschetz projector. -/
theorem stageRealization_obj (s : ℤ)
    (M : (ChowMotive.TateStage.below (k := k) s).FullSubcategory) (i : I) :
    (stageRealization F₀ s).obj M i = ModuleCat.of R
      (LinearMap.range ((F₀.map
        (ChowMotive.TateStage.degreeZero rfl
          (ChowMotive.TateStage.representative M.obj s).p)) i).hom) := rfl

/-- The action at a fixed stage is the original degree-zero correspondence map
restricted to the two actual projector images. -/
@[simp] theorem stageRealization_map_coe (s : ℤ)
    {M N : (ChowMotive.TateStage.below (k := k) s).FullSubcategory}
    (f : M ⟶ N) (i : I) (a : (stageRealization F₀ s).obj M i) :
    (((stageRealization F₀ s).map f i).hom a).val =
      ((F₀.map (ChowMotive.TateStage.degreeZeroMap f.hom s M.property N.property)) i).hom
        a.val := rfl

/-- Composition on the actual images is given by `degreeZeroMap_comp`, with
arbitrary original Tate indices below the common stage. -/
theorem stageRealization_map_comp_coe (s : ℤ)
    {M N P : (ChowMotive.TateStage.below (k := k) s).FullSubcategory}
    (f : M ⟶ N) (g : N ⟶ P) (i : I) (a : (stageRealization F₀ s).obj M i) :
    ((((stageRealization F₀ s).map f ≫ (stageRealization F₀ s).map g) i).hom a).val =
      ((F₀.map (ChowMotive.TateStage.degreeZeroMap f.hom s M.property N.property ≫
        ChowMotive.TateStage.degreeZeroMap g.hom s N.property P.property)) i).hom a.val := by
  rw [← Functor.map_comp, stageRealization_map_coe]
  exact congrArg (fun c => ((F₀.map c) i).hom a.val)
    (ChowMotive.TateStage.degreeZeroMap_comp
      f.hom g.hom s M.property N.property P.property)

end TateStage

namespace NormalizedTate

open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory
open WeilCohomology.MotivicRealization

variable {k : Type z} [Field k] {F : Type v} [Field F]
variable (F₀ : Correspondence.Category k ⥤ GradedObject ℤ (ModuleCat F))

/-- The standalone owner uses the data parent of mathlib's fixed convolution
structure, with the same universe as the coefficient field. -/
local instance gradedTensorStructure :
    MonoidalCategoryStruct (GradedObject ℤ (ModuleCat.{v} F)) :=
  (GradedObject.monoidalCategory (I := ℤ) (C := ModuleCat.{v} F)).toMonoidalCategoryStruct

/-- The Lefschetz line is the actual image of the fixed projective-line
projector, rather than an arbitrarily specified isomorphic object. -/
def line : GradedObject ℤ (ModuleCat F) :=
  (imageExtension F₀).obj (ChowMotive.TateStage.lefschetz k)

/-- The fixed inverse-line candidate is the internal Hom from the actual
Lefschetz image into the unit. -/
abbrev inverseLine : GradedObject ℤ (ModuleCat F) :=
  TateTensor.inverseLine (line F₀)

/-- Cancellation uses the specified evaluation and retains the necessary
Lefschetz-image invertibility hypothesis in its type. -/
def lineEvaluationIso [MonoidalCategory.isInvertibleObject (line F₀)] :
    line F₀ ⊗ inverseLine F₀ ≅ 𝟙_ (GradedObject ℤ (ModuleCat F)) :=
  TateTensor.evaluationIso (line F₀)

/-- The normalized value at a stage: the actual image of the representative's
projector tensored with the fixed integer power `L^(-s)`. The bound making
`s` an admissible stage belongs to the stage functor below. -/
def stageValue (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ) :
    GradedObject ℤ (ModuleCat F) :=
  (imageExtension F₀).obj
      (ChowMotive.TateStage.effective (ChowMotive.TateStage.representative M s)) ⊗
    TateTensor.power (line F₀) (-s)

/-- The object value uses exactly the prescribed stage `max(0, M.X.2)`.
Constructing these values alone makes no assertion about a global extension. -/
def objectValue (M : Karoubi (Correspondence.GradedCategory k)) :
    GradedObject ℤ (ModuleCat F) :=
  stageValue F₀ M (ChowMotive.TateStage.objectStage M)

/-- At one admissible stage, normalization tensors every image map with the
identity of the same fixed integer power. -/
def stageFunctor (s : ℤ) :
    (ChowMotive.TateStage.below (k := k) s).FullSubcategory ⥤
      GradedObject ℤ (ModuleCat F) :=
  stageRealization F₀ s ⋙ tensorRight (TateTensor.power (line F₀) (-s))

@[simp] theorem stageFunctor_obj (s : ℤ)
    (M : (ChowMotive.TateStage.below (k := k) s).FullSubcategory) :
    (stageFunctor F₀ s).obj M = stageValue F₀ M.obj s := rfl

/-- The stage morphism is the restricted degree-zero correspondence tensored
with the identity on the normalization factor. -/
theorem stageFunctor_map (s : ℤ)
    {M N : (ChowMotive.TateStage.below (k := k) s).FullSubcategory}
    (f : M ⟶ N) :
    (stageFunctor F₀ s).map f =
      (imageExtension F₀).map
        (ChowMotive.TateStage.effectiveHom
          ((ChowMotive.TateStage.representative_index M.obj s M.property).trans
            (ChowMotive.TateStage.representative_index N.obj s N.property).symm)
          (ChowMotive.TateStage.map f.hom s)) ⊗ₘ
        𝟙 (TateTensor.power (line F₀) (-s)) := by
  rfl

/-- An original morphism computed at any admissible common stage. Both endpoints
are still stage values; moving them to `objectValue` requires transition maps. -/
def mapAtStage {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    stageValue F₀ M s ⟶ stageValue F₀ N s :=
  (imageExtension F₀).map
      (ChowMotive.TateStage.effectiveHom
        ((ChowMotive.TateStage.representative_index M s hM).trans
          (ChowMotive.TateStage.representative_index N s hN).symm)
        (ChowMotive.TateStage.map f s)) ⊗ₘ
    𝟙 (TateTensor.power (line F₀) (-s))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem mapAtStage_id (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (hM : M.X.2 ≤ s) :
    mapAtStage F₀ (𝟙 M) s hM hM = 𝟙 (stageValue F₀ M s) := by
  unfold mapAtStage
  rw [ChowMotive.TateStage.map_id, ChowMotive.TateStage.effectiveHom_id]
  erw [(imageExtension F₀).map_id]
  exact id_tensorHom_id _ _

set_option backward.isDefEq.respectTransparency false in
theorem mapAtStage_comp {M N P : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : N ⟶ P) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) (hP : P.X.2 ≤ s) :
    mapAtStage F₀ (f ≫ g) s hM hP =
      mapAtStage F₀ f s hM hN ≫ mapAtStage F₀ g s hN hP := by
  unfold mapAtStage
  rw [ChowMotive.TateStage.map_comp]
  erw [ChowMotive.TateStage.effectiveHom_comp
    ((ChowMotive.TateStage.representative_index M s hM).trans
      (ChowMotive.TateStage.representative_index N s hN).symm)
    ((ChowMotive.TateStage.representative_index N s hN).trans
      (ChowMotive.TateStage.representative_index P s hP).symm),
    (imageExtension F₀).map_comp]
  simp only [tensorHom_comp_tensorHom, Category.id_comp]

/-- Changing only the integer label transports the original stage map by
the corresponding object equalities. -/
@[reassoc] theorem mapAtStage_congr
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s t : ℤ)
    (h : s = t) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s)
    (hM' : M.X.2 ≤ t) (hN' : N.X.2 ≤ t) :
    mapAtStage F₀ f s hM hN ≫ eqToHom (congrArg (stageValue F₀ N) h) =
      eqToHom (congrArg (stageValue F₀ M) h) ≫ mapAtStage F₀ f t hM' hN' := by
  subst t
  simp

/-- The deterministic common-stage action uses the maximum of the endpoint
object stages, retaining the original representative correspondence. -/
def commonStageMap {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) :
    stageValue F₀ M (ChowMotive.TateStage.commonStage M N) ⟶
      stageValue F₀ N (ChowMotive.TateStage.commonStage M N) :=
  mapAtStage F₀ f (ChowMotive.TateStage.commonStage M N)
    (ChowMotive.TateStage.index_le_commonStage_left M N)
    (ChowMotive.TateStage.index_le_commonStage_right M N)

/-- At stage zero, normalization recovers the degree-zero image realization by
the right unitor, naturally in every original correspondence at that stage. -/
def stageZeroIso : stageFunctor F₀ 0 ≅ stageRealization F₀ 0 :=
  NatIso.ofComponents (fun M => ρ_ ((stageRealization F₀ 0).obj M))
    (fun f => rightUnitor_naturality ((stageRealization F₀ 0).map f))

/-- On an original degree-zero motive the prescribed object is its actual
projector image, through the canonical right unitor. -/
def degreeZeroObjectIso (M : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 = 0) :
    objectValue F₀ M ≅ (imageExtension F₀).obj (ChowMotive.TateStage.effective M) := by
  have hs : ChowMotive.TateStage.objectStage M = 0 := by
    simp only [ChowMotive.TateStage.objectStage, hM, max_self]
  have hr : ChowMotive.TateStage.representative M 0 = M := by
    simp only [ChowMotive.TateStage.representative, hM, sub_self,
      Int.toNat_zero, ChowMotive.raiseTwistIterate]
  refine eqToIso (show objectValue F₀ M =
      (imageExtension F₀).obj (ChowMotive.TateStage.effective M) ⊗
        𝟙_ (GradedObject ℤ (ModuleCat F)) from ?_) ≪≫ ρ_ _
  dsimp only [objectValue, stageValue]
  rw [hs, hr]
  rfl

section Transitions

variable [F₀.Monoidal] [MonoidalCategory.isInvertibleObject (line F₀)]

/-- On actual images, adding a representative factor tensors with exactly the
fixed Lefschetz image. Both tensor comparisons are explicit restrictions. -/
def raiseImageIso (M : Karoubi (Correspondence.GradedCategory k)) :
    (imageExtension F₀).obj (ChowMotive.TateStage.effective (ChowMotive.raiseTwist M)) ≅
      (imageExtension F₀).obj (ChowMotive.TateStage.effective M) ⊗ line F₀ :=
  eqToIso (congrArg (imageExtension F₀).obj (ChowMotive.TateStage.effective_raiseTwist M)) ≪≫
    (imageTensoratorIso F₀ (ChowMotive.TateStage.effective M)
      (ChowMotive.TateStage.lefschetz k)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The next nonnegative stage cancels its extra Lefschetz factor by the fixed
evaluation against the inverse line. No comparison Iso is an input. -/
def stepIso (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ)
    (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) :
    stageValue F₀ M (s + 1) ≅ stageValue F₀ M s :=
  eqToIso (congrArg (fun Q => (imageExtension F₀).obj
      (ChowMotive.TateStage.effective Q) ⊗ TateTensor.power (line F₀) (-(s + 1)))
    (ChowMotive.TateStage.representative_succ M s hM)) ≪≫
    (raiseImageIso F₀ (ChowMotive.TateStage.representative M s) ⊗ᵢ
      Iso.refl (TateTensor.power (line F₀) (-(s + 1)))) ≪≫
    (by
      simpa only [Int.toNat_of_nonneg h0, stageValue] using
        TateTensor.cancelNegativePowerIso (line F₀)
          ((imageExtension F₀).obj
            (ChowMotive.TateStage.effective (ChowMotive.TateStage.representative M s)))
          s.toNat)

set_option backward.isDefEq.respectTransparency false in
/-- On images, the original next-stage correspondence is the tensor with the
Lefschetz identity through the fixed representative and image comparisons. -/
@[reassoc] theorem imageMap_succ_tensor
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    (imageExtension F₀).map
        (ChowMotive.TateStage.effectiveHom
          ((ChowMotive.TateStage.representative_index M (s + 1) (by omega)).trans
            (ChowMotive.TateStage.representative_index N (s + 1) (by omega)).symm)
          (ChowMotive.TateStage.map f (s + 1))) ≫
        eqToHom (congrArg (fun Q => (imageExtension F₀).obj
          (ChowMotive.TateStage.effective Q))
          (ChowMotive.TateStage.representative_succ N s hN)) ≫
        (raiseImageIso F₀ (ChowMotive.TateStage.representative N s)).hom =
      eqToHom (congrArg (fun Q => (imageExtension F₀).obj
          (ChowMotive.TateStage.effective Q))
          (ChowMotive.TateStage.representative_succ M s hM)) ≫
        (raiseImageIso F₀ (ChowMotive.TateStage.representative M s)).hom ≫
        ((imageExtension F₀).map
          (ChowMotive.TateStage.effectiveHom
            ((ChowMotive.TateStage.representative_index M s hM).trans
              (ChowMotive.TateStage.representative_index N s hN).symm)
            (ChowMotive.TateStage.map f s)) ⊗ₘ 𝟙 (line F₀)) := by
  have he := congrArg (imageExtension F₀).map
    (ChowMotive.TateStage.effectiveMap_succ_tensor f s hM hN)
  rw [← eqToHom_trans
      (congrArg ChowMotive.TateStage.effective (ChowMotive.TateStage.representative_succ N s hN))
      (ChowMotive.TateStage.effective_raiseTwist (ChowMotive.TateStage.representative N s)),
    ← eqToHom_trans
      (congrArg ChowMotive.TateStage.effective (ChowMotive.TateStage.representative_succ M s hM))
      (ChowMotive.TateStage.effective_raiseTwist (ChowMotive.TateStage.representative M s))] at he
  simp only [Functor.map_comp, eqToHom_map, Category.assoc] at he
  simp only [raiseImageIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    imageTensoratorIso, ← Category.assoc] at he ⊢
  rw [he]
  simp only [Category.assoc]
  rw [imageTensoratorInv_naturality]
  erw [(imageExtension F₀).map_id (ChowMotive.TateStage.lefschetz k)]
  rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The one-step normalized comparison is natural in every original motive
morphism, including morphisms between different original Tate indices. -/
theorem stepIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    mapAtStage F₀ f (s + 1) (by omega) (by omega) ≫ (stepIso F₀ N s h0 hN).hom =
      (stepIso F₀ M s h0 hM).hom ≫ mapAtStage F₀ f s hM hN := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, by omega⟩
  have heq {V W : GradedObject ℤ (ModuleCat F)} (h : V = W)
      (P : GradedObject ℤ (ModuleCat F)) :
      eqToHom (congrArg (fun Q => Q ⊗ P) h) = eqToHom h ⊗ₘ 𝟙 P := by
    subst W
    simp
  have he := congrArg
    (fun a => a ⊗ₘ 𝟙 (TateTensor.power (line F₀) (-((n : ℤ) + 1))))
    (imageMap_succ_tensor F₀ f (n : ℤ) hM hN)
  simp only [mapAtStage, stepIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, eqToIso.hom, Int.toNat_natCast]
  rw [heq (congrArg (fun Q => (imageExtension F₀).obj (ChowMotive.TateStage.effective Q))
      (ChowMotive.TateStage.representative_succ N (n : ℤ) hN))
      (TateTensor.power (line F₀) (-((n : ℤ) + 1))),
    heq (congrArg (fun Q => (imageExtension F₀).obj (ChowMotive.TateStage.effective Q))
      (ChowMotive.TateStage.representative_succ M (n : ℤ) hM))
      (TateTensor.power (line F₀) (-((n : ℤ) + 1)))]
  simp only [comp_tensor_id, ← Category.assoc] at he
  simp only [← Category.assoc]
  rw [he]
  simp only [Category.assoc]
  erw [TateTensor.cancelNegativePowerIso_naturality (line F₀)
    ((imageExtension F₀).map (ChowMotive.TateStage.effectiveHom
      ((ChowMotive.TateStage.representative_index M (n : ℤ) hM).trans
        (ChowMotive.TateStage.representative_index N (n : ℤ) hN).symm)
      (ChowMotive.TateStage.map f (n : ℤ)))) n]
  rfl

/-- Repeated normalized changes of stage, always using the same one-step
evaluation and the same parenthesization. -/
def iterateIso (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ)
    (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) :
    (n : ℕ) → stageValue F₀ M (s + n) ≅ stageValue F₀ M s
  | 0 => eqToIso (congrArg (stageValue F₀ M) (add_zero s))
  | n + 1 =>
    eqToIso (congrArg (stageValue F₀ M) (by omega :
      s + (n + 1 : ℕ) = (s + n) + 1)) ≪≫
      stepIso F₀ M (s + n) (by omega) (by omega) ≪≫ iterateIso M s h0 hM n

/-- Iterating the fixed step comparisons preserves the original morphism. -/
@[reassoc] theorem iterateIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) (n : ℕ) :
    mapAtStage F₀ f (s + n) (by omega) (by omega) ≫
        (iterateIso F₀ N s h0 hN n).hom =
      (iterateIso F₀ M s h0 hM n).hom ≫ mapAtStage F₀ f s hM hN := by
  induction n with
  | zero =>
    exact mapAtStage_congr F₀ f (s + 0) s (add_zero s) (by omega) (by omega) hM hN
  | succ n ih =>
    simp only [iterateIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
    have hs := congrArg (fun a => a ≫ (iterateIso F₀ N s h0 hN n).hom)
      (stepIso_naturality F₀ f (s + n) (by omega) (by omega) (by omega))
    simp only [Category.assoc] at hs
    rw [mapAtStage_congr_assoc F₀ f (s + (n + 1 : ℕ)) ((s + n) + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega), hs, ih]

/-- The normalized comparison from any higher stage to an admissible
nonnegative stage. Its length is the actual difference of the two stages. -/
def comparisonIso (M : Karoubi (Correspondence.GradedCategory k)) (s t : ℤ)
    (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hst : s ≤ t) :
    stageValue F₀ M t ≅ stageValue F₀ M s :=
  if h : t = s then eqToIso (congrArg (stageValue F₀ M) h)
  else eqToIso (congrArg (stageValue F₀ M) (by omega : t = s + (t - s).toNat)) ≪≫
      iterateIso F₀ M s h0 hM (t - s).toNat

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem comparisonIso_refl (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) :
    comparisonIso F₀ M s s h0 hM le_rfl = Iso.refl _ := by
  unfold comparisonIso
  rw [dif_pos rfl]
  rfl

/-- A stage comparison has precisely the specified number of one-step factors. -/
theorem comparisonIso_eq_iterate (M : Karoubi (Correspondence.GradedCategory k))
    (s t : ℤ) (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hst : s ≤ t)
    (n : ℕ) (ht : t = s + n) :
    comparisonIso F₀ M s t h0 hM hst =
      eqToIso (congrArg (stageValue F₀ M) ht) ≪≫ iterateIso F₀ M s h0 hM n := by
  subst t
  unfold comparisonIso
  split_ifs with h
  · have hn : n = 0 := by omega
    subst n
    simp only [iterateIso, eqToIso_trans]
  · have hn : (s + (n : ℤ) - s).toNat = n := by omega
    have hrec (m : ℕ) (hm : m = n) (e : s + (n : ℤ) = s + m) :
        eqToIso (congrArg (stageValue F₀ M) e) ≪≫ iterateIso F₀ M s h0 hM m =
          iterateIso F₀ M s h0 hM n := by
      subst m
      simp only [eqToIso_refl, Iso.refl_trans]
    simpa only [eqToIso_refl, Iso.refl_trans] using hrec _ hn (by omega)

/-- Increasing the upper stage appends exactly the prescribed step comparison. -/
theorem comparisonIso_succ (M : Karoubi (Correspondence.GradedCategory k))
    (s t : ℤ) (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hst : s ≤ t) :
    comparisonIso F₀ M s (t + 1) h0 hM (by omega) =
      stepIso F₀ M t (by omega) (by omega) ≪≫ comparisonIso F₀ M s t h0 hM hst := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  rw [comparisonIso_eq_iterate F₀ M s (s + n + 1) h0 hM (by omega) (n + 1) (by omega),
    comparisonIso_eq_iterate F₀ M s (s + n) h0 hM (by omega) n rfl]
  simp only [iterateIso, ← Iso.trans_assoc, eqToIso_trans, eqToIso_refl,
    Iso.refl_trans, Iso.trans_refl]

/-- Relabel the upper stage of the fixed comparison through its canonical equality. -/
theorem comparisonIso_congr_target (M : Karoubi (Correspondence.GradedCategory k))
    (s t r : ℤ) (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hst : s ≤ t) (hsr : s ≤ r)
    (h : t = r) :
    comparisonIso F₀ M s t h0 hM hst =
      eqToIso (congrArg (stageValue F₀ M) h) ≪≫ comparisonIso F₀ M s r h0 hM hsr := by
  subst r
  simp only [eqToIso_refl, Iso.refl_trans]

/-- The fixed normalized comparisons satisfy the stage cocycle equation. -/
theorem comparisonIso_trans (M : Karoubi (Correspondence.GradedCategory k))
    (s t r : ℤ) (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hst : s ≤ t) (htr : t ≤ r) :
    comparisonIso F₀ M t r (by omega) (by omega) htr ≪≫
        comparisonIso F₀ M s t h0 hM hst =
      comparisonIso F₀ M s r h0 hM (hst.trans htr) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = t + n := ⟨(r - t).toNat, by omega⟩
  induction n with
  | zero =>
    rw [comparisonIso_congr_target F₀ M t (t + (0 : ℕ)) t (by omega) (by omega)
        (by omega) le_rfl (by omega),
      comparisonIso_congr_target F₀ M s (t + (0 : ℕ)) t h0 hM (by omega) hst (by omega)]
    simp only [comparisonIso_refl, Iso.trans_refl]
  | succ n ih =>
    rw [comparisonIso_congr_target F₀ M t (t + (n + 1 : ℕ)) ((t + n) + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      comparisonIso_congr_target F₀ M s (t + (n + 1 : ℕ)) ((t + n) + 1)
        h0 hM (by omega) (by omega) (by omega),
      comparisonIso_succ F₀ M t (t + n) (by omega) (by omega) (by omega),
      comparisonIso_succ F₀ M s (t + n) h0 hM (by omega)]
    simp only [Iso.trans_assoc]
    rw [ih (by omega)]

/-- Splitting an iteration into two blocks agrees with the single iteration,
with only the equality reassociating the integer stage indices. -/
theorem iterateIso_trans (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (n m : ℕ) :
    iterateIso F₀ M (s + n) (by omega) (by omega) m ≪≫ iterateIso F₀ M s h0 hM n =
      eqToIso (congrArg (stageValue F₀ M)
        (by omega : (s + n) + m = s + ((n + m : ℕ) : ℤ))) ≪≫
        iterateIso F₀ M s h0 hM (n + m) := by
  have he := comparisonIso_trans F₀ M s (s + n) ((s + n) + m) h0 hM (by omega) (by omega)
  rw [comparisonIso_eq_iterate F₀ M (s + n) ((s + n) + m) (by omega) (by omega)
      (by omega) m rfl,
    comparisonIso_eq_iterate F₀ M s (s + n) h0 hM (by omega) n rfl,
    comparisonIso_eq_iterate F₀ M s ((s + n) + m) h0 hM (by omega) (n + m) (by omega)] at he
  simpa only [eqToIso_refl, Iso.refl_trans] using he

/-- The comparison between any two admissible nonnegative stages is natural. -/
@[reassoc] theorem comparisonIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s t : ℤ)
    (h0 : 0 ≤ s) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) (hst : s ≤ t) :
    mapAtStage F₀ f t (by omega) (by omega) ≫
        (comparisonIso F₀ N s t h0 hN hst).hom =
      (comparisonIso F₀ M s t h0 hM hst).hom ≫ mapAtStage F₀ f s hM hN := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  rw [comparisonIso_eq_iterate F₀ M s (s + n) h0 hM (by omega) n rfl,
    comparisonIso_eq_iterate F₀ N s (s + n) h0 hN (by omega) n rfl]
  simp only [eqToIso_refl, Iso.refl_trans]
  exact iterateIso_naturality F₀ f s h0 hM hN n

/-- Compare a higher-stage value with the prescribed object value. -/
def toObjectIso (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ)
    (hs : ChowMotive.TateStage.objectStage M ≤ s) :
    stageValue F₀ M s ≅ objectValue F₀ M :=
  comparisonIso F₀ M (ChowMotive.TateStage.objectStage M) s
    (ChowMotive.TateStage.objectStage_nonneg M)
    (ChowMotive.TateStage.index_le_objectStage M) hs

/-- Transport to the prescribed object respects an intermediate common stage. -/
theorem toObjectIso_trans (M : Karoubi (Correspondence.GradedCategory k))
    (s t : ℤ) (hs : ChowMotive.TateStage.objectStage M ≤ s) (hst : s ≤ t) :
    comparisonIso F₀ M s t
        ((ChowMotive.TateStage.objectStage_nonneg M).trans hs)
        ((ChowMotive.TateStage.index_le_objectStage M).trans hs) hst ≪≫
        toObjectIso F₀ M s hs = toObjectIso F₀ M t (hs.trans hst) :=
  comparisonIso_trans F₀ M (ChowMotive.TateStage.objectStage M) s t
    (ChowMotive.TateStage.objectStage_nonneg M)
    (ChowMotive.TateStage.index_le_objectStage M) hs hst

/-- Transport the original representative action to the prescribed endpoint
objects, using only the normalized evaluation comparisons. -/
def mapViaStage {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (hM : ChowMotive.TateStage.objectStage M ≤ s)
    (hN : ChowMotive.TateStage.objectStage N ≤ s) :
    objectValue F₀ M ⟶ objectValue F₀ N :=
  (toObjectIso F₀ M s hM).inv ≫
    mapAtStage F₀ f s ((ChowMotive.TateStage.index_le_objectStage M).trans hM)
      ((ChowMotive.TateStage.index_le_objectStage N).trans hN) ≫
    (toObjectIso F₀ N s hN).hom

/-- The global action uses the deterministic maximum common stage. -/
def map {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) :
    objectValue F₀ M ⟶ objectValue F₀ N :=
  mapViaStage F₀ f (ChowMotive.TateStage.commonStage M N)
    (le_max_left _ _) (le_max_right _ _)

@[simp] theorem mapViaStage_id (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (hM : ChowMotive.TateStage.objectStage M ≤ s) :
    mapViaStage F₀ (𝟙 M) s hM hM = 𝟙 (objectValue F₀ M) := by
  simp only [mapViaStage, mapAtStage_id, Category.id_comp, Iso.inv_hom_id]

/-- Composition at a single common stage is already composition on the
prescribed endpoint objects. Stage-independence is needed to compare different
pairwise maxima. -/
theorem mapViaStage_comp {M N P : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : N ⟶ P) (s : ℤ)
    (hM : ChowMotive.TateStage.objectStage M ≤ s)
    (hN : ChowMotive.TateStage.objectStage N ≤ s)
    (hP : ChowMotive.TateStage.objectStage P ≤ s) :
    mapViaStage F₀ (f ≫ g) s hM hP =
      mapViaStage F₀ f s hM hN ≫ mapViaStage F₀ g s hN hP := by
  simp only [mapViaStage, mapAtStage_comp F₀ f g s _
    ((ChowMotive.TateStage.index_le_objectStage N).trans hN) _,
    Category.assoc, Iso.hom_inv_id_assoc]

@[simp] theorem map_id (M : Karoubi (Correspondence.GradedCategory k)) :
    map F₀ (𝟙 M) = 𝟙 (objectValue F₀ M) :=
  mapViaStage_id F₀ M _ _

/-- Computing at a higher common stage gives exactly the same map on the
prescribed object values. -/
theorem mapViaStage_eq_of_le
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s t : ℤ)
    (hM : ChowMotive.TateStage.objectStage M ≤ s)
    (hN : ChowMotive.TateStage.objectStage N ≤ s) (hst : s ≤ t) :
    mapViaStage F₀ f t (hM.trans hst) (hN.trans hst) = mapViaStage F₀ f s hM hN := by
  unfold mapViaStage
  rw [← toObjectIso_trans F₀ M s t hM hst, ← toObjectIso_trans F₀ N s t hN hst]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [comparisonIso_naturality_assoc F₀ f s t
    ((ChowMotive.TateStage.objectStage_nonneg M).trans hM)
    ((ChowMotive.TateStage.index_le_objectStage M).trans hM)
    ((ChowMotive.TateStage.index_le_objectStage N).trans hN) hst]
  simp only [Iso.inv_hom_id_assoc]

/-- Every admissible common stage computes the deterministic global action. -/
theorem map_eq_mapViaStage
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (hM : ChowMotive.TateStage.objectStage M ≤ s)
    (hN : ChowMotive.TateStage.objectStage N ≤ s) :
    map F₀ f = mapViaStage F₀ f s hM hN :=
  (mapViaStage_eq_of_le F₀ f (ChowMotive.TateStage.commonStage M N) s
    (le_max_left _ _) (le_max_right _ _) (max_le hM hN)).symm

/-- A common stage for all three objects identifies composition with the
actions defined using the two pairwise maximum stages. -/
theorem map_comp {M N P : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : N ⟶ P) : map F₀ (f ≫ g) = map F₀ f ≫ map F₀ g := by
  let s := max (ChowMotive.TateStage.commonStage M N) (ChowMotive.TateStage.objectStage P)
  have hM : ChowMotive.TateStage.objectStage M ≤ s :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hN : ChowMotive.TateStage.objectStage N ≤ s :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hP : ChowMotive.TateStage.objectStage P ≤ s := le_max_right _ _
  rw [map_eq_mapViaStage F₀ (f ≫ g) s hM hP, map_eq_mapViaStage F₀ f s hM hN,
    map_eq_mapViaStage F₀ g s hN hP, mapViaStage_comp F₀ f g s hM hN hP]

/-- The normalized global Tate realization. Its object stage and common
morphism stage are fixed maxima, and its transitions use the fixed evaluation.
The necessary Lefschetz-image invertibility assumption remains explicit. -/
def functor : Karoubi (Correspondence.GradedCategory k) ⥤
    GradedObject ℤ (ModuleCat F) where
  obj := objectValue F₀
  map := map F₀
  map_id := map_id F₀
  map_comp := map_comp F₀

@[simp] theorem functor_obj (M : Karoubi (Correspondence.GradedCategory k)) :
    (functor F₀).obj M = stageValue F₀ M (max 0 M.X.2) := rfl

/-- The global functor acts by the original degree-zero representative map at
any higher common stage, conjugated by the specified normalized comparisons. -/
theorem functor_map {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (hM : ChowMotive.TateStage.objectStage M ≤ s)
    (hN : ChowMotive.TateStage.objectStage N ≤ s) :
    (functor F₀).map f = mapViaStage F₀ f s hM hN := map_eq_mapViaStage F₀ f s hM hN

/-- Restricting the global realization to an admissible nonnegative stage
recovers the normalized stage functor naturally. -/
def stageComparison (s : ℤ) (h0 : 0 ≤ s) :
    (ChowMotive.TateStage.below (k := k) s).ι ⋙ functor F₀ ≅ stageFunctor F₀ s :=
  NatIso.ofComponents
    (fun M => (toObjectIso F₀ M.obj s (max_le h0 M.property)).symm)
    (fun {M N} f => by
      change map F₀ f.hom ≫ (toObjectIso F₀ N.obj s _).inv =
        (toObjectIso F₀ M.obj s _).inv ≫ (stageFunctor F₀ s).map f
      rw [map_eq_mapViaStage F₀ f.hom s (max_le h0 M.property) (max_le h0 N.property)]
      simp only [mapViaStage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl)

/-- In particular, the global realization restricts naturally to the actual
degree-zero projector images at stage zero. -/
def stageZeroComparison :
    (ChowMotive.TateStage.below (k := k) 0).ι ⋙ functor F₀ ≅ stageRealization F₀ 0 :=
  stageComparison F₀ 0 le_rfl ≪≫ stageZeroIso F₀

set_option backward.isDefEq.respectTransparency false in
/-- On original degree-zero motives, the existing object comparison is natural
for their original effective morphisms. -/
@[reassoc] theorem degreeZeroObjectIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) :
    (functor F₀).map f ≫ (degreeZeroObjectIso F₀ N hN).hom =
      (degreeZeroObjectIso F₀ M hM).hom ≫
        (imageExtension F₀).map (ChowMotive.TateStage.effectiveHom (hM.trans hN.symm) f) := by
  rcases M with ⟨⟨X, m⟩, p, hp⟩
  rcases N with ⟨⟨Y, n⟩, q, hq⟩
  change m = 0 at hM
  change n = 0 at hN
  subst m
  subst n
  change map F₀ f ≫ _ = _
  rw [map_eq_mapViaStage F₀ f 0 (le_refl _) (le_refl _)]
  simp only [mapViaStage, toObjectIso, comparisonIso_refl, Iso.refl_inv,
    Iso.refl_hom, Category.id_comp, Category.comp_id, degreeZeroObjectIso,
    eqToIso_refl, Iso.refl_trans]
  simp only [mapAtStage, ChowMotive.TateStage.map, ChowMotive.TateStage.comparison,
    sub_self, Int.toNat_zero, ChowMotive.raiseTwistIterateIso, Iso.refl_hom,
    Iso.refl_inv, Category.id_comp, Category.comp_id]
  let M₀ : Karoubi (Correspondence.GradedCategory k) := ⟨(X, 0), p, hp⟩
  let N₀ : Karoubi (Correspondence.GradedCategory k) := ⟨(Y, 0), q, hq⟩
  change
    ((comparisonIso F₀ M₀ 0 0 le_rfl le_rfl le_rfl).inv ≫
        ((imageExtension F₀).map
          (ChowMotive.TateStage.effectiveHom (M := M₀) (N := N₀) rfl
            (𝟙 M₀ ≫ f ≫ 𝟙 N₀)) ⊗ₘ 𝟙 (𝟙_ (GradedObject ℤ (ModuleCat F)))) ≫
        (comparisonIso F₀ N₀ 0 0 le_rfl le_rfl le_rfl).hom) ≫
        (ρ_ ((imageExtension F₀).obj (ChowMotive.TateStage.effective N₀))).hom =
      (ρ_ ((imageExtension F₀).obj (ChowMotive.TateStage.effective M₀))).hom ≫
        (imageExtension F₀).map (ChowMotive.TateStage.effectiveHom (M := M₀) (N := N₀) rfl f)
  rw [comparisonIso_refl, comparisonIso_refl]
  simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  erw [Category.comp_id f,
    Category.comp_id ((imageExtension F₀).map
      (ChowMotive.TateStage.effectiveHom (M := M₀) (N := N₀) rfl f) ⊗ₘ
        𝟙 (𝟙_ (GradedObject ℤ (ModuleCat F))))]
  simpa only [tensorHom_id] using rightUnitor_naturality ((imageExtension F₀).map
    (ChowMotive.TateStage.effectiveHom (M := M₀) (N := N₀) rfl f))

/-- The actual image functor on original motives whose Tate index is zero. -/
def degreeZeroImageFunctor :
    ObjectProperty.FullSubcategory (fun M : Karoubi (Correspondence.GradedCategory k) => M.X.2 = 0) ⥤
      GradedObject ℤ (ModuleCat F) where
  obj M := (imageExtension F₀).obj (ChowMotive.TateStage.effective M.obj)
  map {M N} f := (imageExtension F₀).map
    (ChowMotive.TateStage.effectiveHom (M.property.trans N.property.symm) f.hom)
  map_id M := by simp
  map_comp {M N P} f g := by
    rw [ObjectProperty.FullSubcategory.comp_hom,
      ChowMotive.TateStage.effectiveHom_comp
        (M.property.trans N.property.symm) (N.property.trans P.property.symm), Functor.map_comp]

/-- The global realization extends the original degree-zero image functor
through the already specified object comparisons. -/
def degreeZeroComparison :
    ObjectProperty.ι (fun M : Karoubi (Correspondence.GradedCategory k) => M.X.2 = 0) ⋙ functor F₀ ≅
      degreeZeroImageFunctor F₀ :=
  NatIso.ofComponents (fun M => degreeZeroObjectIso F₀ M.obj M.property)
    (fun f => degreeZeroObjectIso_naturality F₀ f.hom _ _)

/-- The global unit comparison uses the degree-zero comparison at the point,
then the explicit unit of the actual-image extension. -/
def unitIso :
    𝟙_ (GradedObject ℤ (ModuleCat F)) ≅
      (functor F₀).obj (𝟙_ (Karoubi (Correspondence.GradedCategory k))) :=
  imageUnitIso F₀ ≪≫
    (imageExtension F₀).mapIso (eqToIso ChowMotive.TateStage.effective_unit).symm ≪≫
    (degreeZeroObjectIso F₀ _ rfl).symm

/-- At the effective point the global unit is exactly the restricted ambient unit. -/
@[reassoc] theorem unitIso_hom_comparison :
    (unitIso F₀).hom ≫ (degreeZeroObjectIso F₀ _ rfl).hom ≫
        (imageExtension F₀).map (eqToHom ChowMotive.TateStage.effective_unit) =
      (imageUnitIso F₀).hom := by
  simp [unitIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The reverse unit map uses the original inverse unit after the specified
degree-zero image comparison. -/
theorem unitIso_inv :
    (unitIso F₀).inv =
      (degreeZeroObjectIso F₀ _ rfl).hom ≫
        (imageExtension F₀).map (eqToHom ChowMotive.TateStage.effective_unit) ≫
          (imageUnitIso F₀).inv := by
  simp [unitIso, Category.assoc]

/-- Comparison for a tensor of original degree-zero motives, retaining the
equality of the actual tensor projector. -/
def degreeZeroTensorComparisonIso (M N : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) :
    (functor F₀).obj (M ⊗ N) ≅
      (imageExtension F₀).obj
        (ChowMotive.TateStage.effective M ⊗ ChowMotive.TateStage.effective N) :=
  degreeZeroObjectIso F₀ (M ⊗ N) (by change M.X.2 + N.X.2 = 0; omega) ≪≫
    (imageExtension F₀).mapIso (eqToIso (ChowMotive.TateStage.effective_tensor M N))

/-- The tensor comparison on original degree-zero motives. Both directions are
explicit compositions of projector-image comparisons and right unitors.
No tensor structure on a bounded-stage subcategory is used. -/
def degreeZeroTensoratorIso (M N : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) :
    (functor F₀).obj M ⊗ (functor F₀).obj N ≅ (functor F₀).obj (M ⊗ N) :=
  (degreeZeroObjectIso F₀ M hM ⊗ᵢ degreeZeroObjectIso F₀ N hN) ≪≫
    imageTensoratorIso F₀ (ChowMotive.TateStage.effective M)
      (ChowMotive.TateStage.effective N) ≪≫
    (degreeZeroTensorComparisonIso F₀ M N hM hN).symm

set_option backward.isDefEq.respectTransparency false in
/-- After comparison with effective images, the tensorator has the explicit
ambient restriction formula. -/
@[reassoc] theorem degreeZeroTensoratorIso_hom_comparison
    (M N : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) :
    (degreeZeroTensoratorIso F₀ M N hM hN).hom ≫
        (degreeZeroTensorComparisonIso F₀ M N hM hN).hom =
      ((degreeZeroObjectIso F₀ M hM).hom ⊗ₘ (degreeZeroObjectIso F₀ N hN).hom) ≫
        imageTensoratorHom F₀ (ChowMotive.TateStage.effective M)
          (ChowMotive.TateStage.effective N) := by
  simp [degreeZeroTensoratorIso, imageTensoratorIso, Category.assoc] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The reverse degree-zero tensor comparison restricts the ambient inverse
tensorator and then uses the two fixed inverse object comparisons. -/
theorem degreeZeroTensoratorIso_inv
    (M N : Karoubi (Correspondence.GradedCategory k))
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) :
    (degreeZeroTensoratorIso F₀ M N hM hN).inv =
      (degreeZeroTensorComparisonIso F₀ M N hM hN).hom ≫
        imageTensoratorInv F₀ (ChowMotive.TateStage.effective M)
          (ChowMotive.TateStage.effective N) ≫
        ((degreeZeroObjectIso F₀ M hM).inv ⊗ₘ (degreeZeroObjectIso F₀ N hN).inv) := by
  simp [degreeZeroTensoratorIso, imageTensoratorIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison for the tensor projector is natural in the original maps. -/
@[reassoc] theorem degreeZeroTensorComparisonIso_naturality
    {M N P Q : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : P ⟶ Q)
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) (hP : P.X.2 = 0) (hQ : Q.X.2 = 0) :
    (functor F₀).map (f ⊗ₘ g) ≫
        (degreeZeroTensorComparisonIso F₀ N Q hN hQ).hom =
      (degreeZeroTensorComparisonIso F₀ M P hM hP).hom ≫
        (imageExtension F₀).map
          (ChowMotive.TateStage.effectiveHom (hM.trans hN.symm) f ⊗ₘ
            ChowMotive.TateStage.effectiveHom (hP.trans hQ.symm) g) := by
  simp only [degreeZeroTensorComparisonIso, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, ← Category.assoc]
  rw [degreeZeroObjectIso_naturality F₀ (f ⊗ₘ g)
    (by change M.X.2 + P.X.2 = 0; omega) (by change N.X.2 + Q.X.2 = 0; omega)]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [ChowMotive.TateStage.effectiveHom_tensor (hM.trans hN.symm) (hP.trans hQ.symm)]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit degree-zero tensorator is natural in both arguments. -/
@[reassoc] theorem degreeZeroTensoratorIso_naturality
    {M N P Q : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : P ⟶ Q)
    (hM : M.X.2 = 0) (hN : N.X.2 = 0) (hP : P.X.2 = 0) (hQ : Q.X.2 = 0) :
    ((functor F₀).map f ⊗ₘ (functor F₀).map g) ≫
        (degreeZeroTensoratorIso F₀ N Q hN hQ).hom =
      (degreeZeroTensoratorIso F₀ M P hM hP).hom ≫ (functor F₀).map (f ⊗ₘ g) := by
  apply (cancel_mono (degreeZeroTensorComparisonIso F₀ N Q hN hQ).hom).mp
  simp only [Category.assoc, degreeZeroTensoratorIso_hom_comparison,
    degreeZeroTensorComparisonIso_naturality F₀ f g hM hN hP hQ,
    degreeZeroTensoratorIso_hom_comparison_assoc]
  rw [tensorHom_comp_tensorHom_assoc,
    degreeZeroObjectIso_naturality F₀ f hM hN,
    degreeZeroObjectIso_naturality F₀ g hP hQ, ← tensorHom_comp_tensorHom_assoc,
    imageTensoratorHom_naturality]

/-- Iterated effective raising adds precisely the fixed nonnegative power of
the actual Lefschetz image, with the same left-associated recursion. -/
def raisePowerImageIso (M : Karoubi (Correspondence.GradedCategory k)) :
    (n : ℕ) →
      (imageExtension F₀).obj (ChowMotive.TateStage.effective
        (ChowMotive.raiseTwistIterate M n)) ≅
      (imageExtension F₀).obj (ChowMotive.TateStage.effective M) ⊗
        TateTensor.natPower (line F₀) n
  | 0 => (ρ_ _).symm
  | n + 1 =>
    raiseImageIso F₀ (ChowMotive.raiseTwistIterate M n) ≪≫
      (raisePowerImageIso M n ⊗ᵢ Iso.refl (line F₀)) ≪≫
      α_ _ (TateTensor.natPower (line F₀) n) (line F₀)

/-- The object formula from the motive's original integer Tate index. -/
def formulaValue (M : Karoubi (Correspondence.GradedCategory k)) :
    GradedObject ℤ (ModuleCat F) :=
  (imageExtension F₀).obj (ChowMotive.TateStage.effective M) ⊗
    TateTensor.power (line F₀) (-M.X.2)

set_option backward.isDefEq.respectTransparency false in
/-- Compare the prescribed maximum-stage value with the original formula for
every integer Tate index. The negative branch uses the actual raised projector,
and the nonnegative branch requires no raising. -/
def objectFormulaIso (M : Karoubi (Correspondence.GradedCategory k)) :
    (functor F₀).obj M ≅ formulaValue F₀ M := by
  by_cases hm : 0 ≤ M.X.2
  · have hs : ChowMotive.TateStage.objectStage M = M.X.2 := max_eq_right hm
    have hr : ChowMotive.TateStage.representative M M.X.2 = M := by
      simp only [ChowMotive.TateStage.representative, sub_self, Int.toNat_zero,
        ChowMotive.raiseTwistIterate]
    exact eqToIso (by
      change stageValue F₀ M (ChowMotive.TateStage.objectStage M) = formulaValue F₀ M
      simp only [hs, stageValue, hr, formulaValue])
  · have hs : ChowMotive.TateStage.objectStage M = 0 := max_eq_left (by omega)
    let n := (-M.X.2).toNat
    have hn : (n : ℤ) = -M.X.2 := Int.toNat_of_nonneg (by omega)
    refine eqToIso (show objectValue F₀ M =
        (imageExtension F₀).obj (ChowMotive.TateStage.effective
          (ChowMotive.raiseTwistIterate M n)) ⊗
            𝟙_ (GradedObject ℤ (ModuleCat F)) from ?_) ≪≫
      ρ_ _ ≪≫ raisePowerImageIso F₀ M n ≪≫
      eqToIso (congrArg (fun W =>
        (imageExtension F₀).obj (ChowMotive.TateStage.effective M) ⊗ W) ?_)
    · simp only [objectValue, hs, stageValue, neg_zero, TateTensor.power_zero,
        ChowMotive.TateStage.representative, zero_sub]
      rfl
    · rw [← TateTensor.power_natCast, hn]

/-- Compare any admissible higher stage with the same original-index formula,
using precisely the existing normalized stage transitions. -/
def stageFormulaIso (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ)
    (hs : ChowMotive.TateStage.objectStage M ≤ s) :
    stageValue F₀ M s ≅ formulaValue F₀ M :=
  toObjectIso F₀ M s hs ≪≫ objectFormulaIso F₀ M

/-- The formula comparison is independent of the admissible stage: raising
the stage and then comparing gives the same specified map. -/
theorem stageFormulaIso_transition (M : Karoubi (Correspondence.GradedCategory k))
    (s t : ℤ) (hs : ChowMotive.TateStage.objectStage M ≤ s) (hst : s ≤ t) :
    comparisonIso F₀ M s t
        ((ChowMotive.TateStage.objectStage_nonneg M).trans hs)
        ((ChowMotive.TateStage.index_le_objectStage M).trans hs) hst ≪≫
        stageFormulaIso F₀ M s hs = stageFormulaIso F₀ M t (hs.trans hst) := by
  simp only [stageFormulaIso, ← Iso.trans_assoc, toObjectIso_trans]

/-- Tensor comparison for the original formula at arbitrary integer indices.
It combines the two actual tensor projectors and adds their fixed powers. -/
def formulaTensoratorIso (M N : Karoubi (Correspondence.GradedCategory k)) :
    formulaValue F₀ M ⊗ formulaValue F₀ N ≅ formulaValue F₀ (M ⊗ N) :=
  TateTensor.tensorShuffleIso
      ((imageExtension F₀).obj (ChowMotive.TateStage.effective M))
      (TateTensor.power (line F₀) (-M.X.2))
      ((imageExtension F₀).obj (ChowMotive.TateStage.effective N))
      (TateTensor.power (line F₀) (-N.X.2)) ≪≫
    ((imageTensoratorIso F₀ (ChowMotive.TateStage.effective M)
        (ChowMotive.TateStage.effective N) ≪≫
        (imageExtension F₀).mapIso
          (eqToIso (ChowMotive.TateStage.effective_tensor M N)).symm) ⊗ᵢ
      (TateTensor.powerAddIso (line F₀) (-M.X.2) (-N.X.2) ≪≫
        eqToIso (congrArg (TateTensor.power (line F₀))
          (by change -M.X.2 + -N.X.2 = -(M.X.2 + N.X.2); omega))))

/-- The fixed tensor comparison on all objects of the global realization.
Both directions are explicit; functorial coherence is a separate obligation. -/
def tensoratorIso (M N : Karoubi (Correspondence.GradedCategory k)) :
    (functor F₀).obj M ⊗ (functor F₀).obj N ≅ (functor F₀).obj (M ⊗ N) :=
  (objectFormulaIso F₀ M ⊗ᵢ objectFormulaIso F₀ N) ≪≫
    formulaTensoratorIso F₀ M N ≪≫ (objectFormulaIso F₀ (M ⊗ N)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The global tensor comparison is exactly the comparison on the original
formula after the prescribed object comparisons. -/
@[reassoc] theorem tensoratorIso_hom_comparison
    (M N : Karoubi (Correspondence.GradedCategory k)) :
    (tensoratorIso F₀ M N).hom ≫ (objectFormulaIso F₀ (M ⊗ N)).hom =
      ((objectFormulaIso F₀ M).hom ⊗ₘ (objectFormulaIso F₀ N).hom) ≫
        (formulaTensoratorIso F₀ M N).hom := by
  simp [tensoratorIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The reverse comparison uses the explicitly supplied reverse maps. -/
@[reassoc] theorem tensoratorIso_inv_comparison
    (M N : Karoubi (Correspondence.GradedCategory k)) :
    (objectFormulaIso F₀ (M ⊗ N)).hom ≫ (formulaTensoratorIso F₀ M N).inv =
      (tensoratorIso F₀ M N).inv ≫
        ((objectFormulaIso F₀ M).hom ⊗ₘ (objectFormulaIso F₀ N).hom) := by
  simp [tensoratorIso, Category.assoc, tensorHom_comp_tensorHom]

end Transitions

end NormalizedTate


end WeilCohomology.CorrespondenceRealization
