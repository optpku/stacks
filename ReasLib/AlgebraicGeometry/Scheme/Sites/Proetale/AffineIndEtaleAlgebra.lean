module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtale
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Objects

/-!
# Spectra and global sections of affine ind-étale objects
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty Opposite AlgebraicGeometry CommAlgCat
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ProEt

/-- Global sections of an affine ind-étale object are an algebra over the base. -/
instance AffineIndEtale.instAlgebra (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) : Algebra Γ(S, ⊤) Γ(U.obj.left, ⊤) :=
  (U.obj.hom.appTop).hom.toAlgebra

/-- The structure map of `AffineIndEtale.instAlgebra` is the map on global sections. -/
theorem AffineIndEtale.algebraMap_eq (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    algebraMap Γ(S, ⊤) Γ(U.obj.left, ⊤) = (U.obj.hom.appTop).hom := rfl

/-- The spectrum of an ind-étale `Γ(S, ⊤)`-algebra, as a scheme over `S`. -/
def AffineIndEtale.specHom (S : Scheme.{u}) [IsAffine S]
    (C : CommAlgCat.IndEtale.{u} Γ(S, ⊤)) :
    Spec (CommRingCat.of (C : Type u)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) C)) ≫ S.isoSpec.inv

/-- Spectra of ind-étale algebras are weakly étale over an affine base. -/
instance AffineIndEtale.specHom_weaklyEtale (S : Scheme.{u}) [IsAffine S]
    (C : CommAlgCat.IndEtale.{u} Γ(S, ⊤)) :
    WeaklyEtale (specHom S C) := sorry

/-- The map on global sections of `specHom` is ind-étale. -/
theorem AffineIndEtale.specHom_appTop_indEtale (S : Scheme.{u}) [IsAffine S]
    (C : CommAlgCat.IndEtale.{u} Γ(S, ⊤)) :
    ((specHom S C).appTop).hom.IndEtale := by
  letI : Algebra Γ(S, ⊤) Γ(Spec (CommRingCat.of (C : Type u)), ⊤) :=
    ((specHom S C).appTop).hom.toAlgebra
  apply RingHom.IndEtale.Raw.algebraMap_iff.mp
  change MorphismProperty.ind.{u, u, u + 1} CommRingCat.etale (specHom S C).appTop
  have h := RingHom.IndEtale.Raw.algebraMap_iff.mpr C.property
  letI : IsIso S.isoSpec.inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map S.isoSpec.inv.op))
  have h₁ := MorphismProperty.RespectsIso.precomp
    (MorphismProperty.ind.{u, u, u + 1} CommRingCat.etale)
    (S.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(S, ⊤)).hom)
    (CommRingCat.ofHom (algebraMap Γ(S, ⊤) C)) h
  have h₂ := MorphismProperty.RespectsIso.postcomp
    (MorphismProperty.ind.{u, u, u + 1} CommRingCat.etale)
    (Scheme.ΓSpecIso (CommRingCat.of (C : Type u))).inv _ h₁
  convert h₂ using 1
  simp only [specHom, Scheme.Hom.comp_appTop, Category.assoc]
  apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of (C : Type u))).hom).mp
  simp only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- Spectrum maps of algebra homomorphisms commute with the maps to the base. -/
private theorem AffineIndEtale.ofIndEtale_map_w (S : Scheme.{u}) [IsAffine S]
    {C D : (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ} (f : C ⟶ D) :
    Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom) ≫ specHom S D.unop =
      specHom S C.unop := by
  change Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) D.unop)) ≫ S.isoSpec.inv) =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) C.unop)) ≫ S.isoSpec.inv
  rw [← Category.assoc, ← Spec.map_comp]
  have h₀ : f.unop.hom.hom.toRingHom.comp (algebraMap Γ(S, ⊤) (D.unop : Type u)) =
      algebraMap Γ(S, ⊤) (C.unop : Type u) := by
    ext x
    exact f.unop.hom.hom.commutes x
  rw [← CommRingCat.ofHom_comp]
  rw [h₀]


/-- Global sections as a functor from affine ind-étale objects to opposite
ind-étale algebras. -/
def AffineIndEtale.toIndEtale (S : Scheme.{u}) [IsAffine S] :
    AffineIndEtale S ⥤ (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ where
  obj U :=
    op (CommAlgCat.IndEtale.of Γ(S, ⊤) Γ(U.obj.left, ⊤) U.property.2)
  map {U V} f :=
    (CommAlgCat.IndEtale.ofHom V.property.2 U.property.2
      { (f.hom.left.appTop).hom with
          commutes' := fun r => by
            change ((f.hom.left ≫ V.obj.hom).appTop) r = U.obj.hom.appTop r
            exact congrArg (fun k : U.obj.left ⟶ S => k.appTop r)
              (MorphismProperty.Over.w f.hom) }).op
  map_id := by
    intro U
    apply Quiver.Hom.unop_inj
    ext x
    change (CommRingCat.Hom.hom (Scheme.Hom.appTop (𝟙 U.obj.left))) x = x
    rfl
  map_comp := by
    intro U V W f g
    apply Quiver.Hom.unop_inj
    ext x
    change (CommRingCat.Hom.hom ((f.hom.left ≫ g.hom.left).appTop)) x = _
    simp

/-- The underlying algebra of `toIndEtale` is the ring of global sections. -/
theorem AffineIndEtale.toIndEtale_obj (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    ((toIndEtale S).obj U).unop =
      CommAlgCat.IndEtale.of Γ(S, ⊤) Γ(U.obj.left, ⊤) U.property.2 := rfl

/-- Spectra of ind-étale algebras as a functor to affine ind-étale objects. -/
def AffineIndEtale.ofIndEtale (S : Scheme.{u}) [IsAffine S] :
    (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ ⥤ AffineIndEtale S where
  obj C := AffineIndEtale.mk (specHom S C.unop) (specHom_appTop_indEtale S C.unop)
  map {C D} f :=
    homMk (MorphismProperty.Over.homMk
      (Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom))
      (by exact AffineIndEtale.ofIndEtale_map_w S f))
  map_id := by
    intro U
    apply ObjectProperty.hom_ext
    apply MorphismProperty.Over.Hom.ext
    exact Spec.map_id _
  map_comp := by
    intro U V W f g
    apply ObjectProperty.hom_ext
    apply MorphismProperty.Over.Hom.ext
    change Spec.map
      (CommRingCat.ofHom g.unop.hom.hom.toRingHom ≫
        CommRingCat.ofHom f.unop.hom.hom.toRingHom) = _
    exact Spec.map_comp _ _

/-- The underlying scheme of `ofIndEtale` is the spectrum of the algebra. -/
theorem AffineIndEtale.ofIndEtale_obj (S : Scheme.{u}) [IsAffine S]
    (C : (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ) :
    ((ofIndEtale S).obj C).obj.left = Spec (CommRingCat.of (C.unop : Type u)) :=
  rfl

/-- The affine spectrum comparison commutes with the structure map to the base. -/
private theorem AffineIndEtale.ofIndEtaleCounitApp_w (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    U.obj.left.isoSpec.inv ≫ U.obj.hom =
      specHom S ((toIndEtale S).obj U).unop := by
  letI : IsAffine U.obj.left := U.property.1
  have h := Scheme.isoSpec_inv_naturality (X := U.obj.left) (Y := S) U.obj.hom
  change U.obj.left.isoSpec.inv ≫ U.obj.hom =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) Γ(U.obj.left, ⊤))) ≫ S.isoSpec.inv
  exact h.symm


/-- The comparison from the spectrum of global sections back to an affine
ind-étale object. -/
def AffineIndEtale.ofIndEtaleCounitApp (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    (ofIndEtale S).obj ((toIndEtale S).obj U) ⟶ U :=
  homMk (MorphismProperty.Over.homMk U.obj.left.isoSpec.inv
    (by exact AffineIndEtale.ofIndEtaleCounitApp_w S U))

/-- The underlying scheme morphism of `ofIndEtaleCounitApp` is `isoSpec.inv`. -/
theorem AffineIndEtale.ofIndEtaleCounitApp_left (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    (ofIndEtaleCounitApp S U).hom.left = U.obj.left.isoSpec.inv := rfl

/-- Global sections undo conjugation of a spectrum map by affine comparisons. -/
private theorem AffineIndEtale.appTop_conjugate {X Y : Scheme.{u}}
    [IsAffine X] [IsAffine Y] (g : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) :
    (X.isoSpec.hom ≫ Spec.map g ≫ Y.isoSpec.inv).appTop = g := by
  apply Spec.map_injective
  apply (cancel_epi X.isoSpec.hom).mp
  rw [Scheme.isoSpec_hom_naturality]
  simp

/-- Taking spectra undoes conjugation of global sections of a spectrum morphism. -/
private theorem AffineIndEtale.spec_conjugate_appTop {R T : CommRingCat.{u}}
    (f : Spec R ⟶ Spec T) :
    Spec.map ((Scheme.ΓSpecIso T).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso R).hom) = f := by
  simp only [Spec.map_comp, Category.assoc]
  rw [← Scheme.isoSpec_Spec_hom, ← Scheme.isoSpec_Spec_inv]
  rw [Scheme.isoSpec_inv_naturality]
  simp

/-- A conjugated spectrum map lies over the base when its ring map preserves scalars. -/
private theorem AffineIndEtale.conjugate_over {X Y S : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine S]
    (p : X ⟶ S) (q : Y ⟶ S) (g : Γ(Y, ⊤) ⟶ Γ(X, ⊤))
    (h : q.appTop ≫ g = p.appTop) :
    (X.isoSpec.hom ≫ Spec.map g ≫ Y.isoSpec.inv) ≫ q = p := by
  rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality q,
    ← Category.assoc (Spec.map g), ← Spec.map_comp, h,
    Scheme.isoSpec_inv_naturality p]
  simp

/-- Conjugated global sections recover any morphism of affine schemes. -/
private theorem AffineIndEtale.conjugate_morphism {X Y : Scheme.{u}}
    [IsAffine X] [IsAffine Y] (f : X ⟶ Y) :
    X.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv = f := by
  rw [Scheme.isoSpec_inv_naturality]
  simp

/-- Global sections are fully faithful on affine ind-étale objects, with preimages
obtained by conjugating spectrum maps by the affine comparison isomorphisms. -/
def AffineIndEtale.toIndEtaleFullyFaithful (S : Scheme.{u}) [IsAffine S] :
    (AffineIndEtale.toIndEtale S).FullyFaithful where
  preimage {U V} f :=
    homMk (MorphismProperty.Over.homMk
      (U.obj.left.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom) ≫ V.obj.left.isoSpec.inv)
      (by
        exact AffineIndEtale.conjugate_over
          (X := U.obj.left) (Y := V.obj.left) (S := S) U.obj.hom V.obj.hom
          (CommRingCat.ofHom f.unop.hom.hom.toRingHom)
          (by ext r; exact f.unop.hom.hom.commutes r)))
  map_preimage := by
    intro U V f
    apply Quiver.Hom.unop_inj
    ext x
    exact congrArg (fun k : Γ(V.obj.left, ⊤) ⟶ Γ(U.obj.left, ⊤) => k x)
      (AffineIndEtale.appTop_conjugate
        (CommRingCat.ofHom f.unop.hom.hom.toRingHom))
  preimage_map := by
    intro U V f
    apply ObjectProperty.hom_ext
    apply MorphismProperty.Over.Hom.ext
    change U.obj.left.isoSpec.hom ≫ Spec.map f.hom.left.appTop ≫
      V.obj.left.isoSpec.inv = f.hom.left
    exact AffineIndEtale.conjugate_morphism
      (X := U.obj.left) (Y := V.obj.left) f.hom.left

/-- Conjugating global sections by the canonical spectrum comparisons preserves scalars. -/
private theorem AffineIndEtale.ofIndEtalePreimage_commutes (S : Scheme.{u}) [IsAffine S]
    {C D : (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ}
    (f : (ofIndEtale S).obj C ⟶ (ofIndEtale S).obj D) (r : Γ(S, ⊤)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (D.unop : Type u))).inv ≫
        f.hom.left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (C.unop : Type u))).hom).hom)
      (algebraMap Γ(S, ⊤) D.unop r) = algebraMap Γ(S, ⊤) C.unop r := by
  let g : CommRingCat.of (D.unop : Type u) ⟶ CommRingCat.of (C.unop : Type u) :=
    (Scheme.ΓSpecIso (CommRingCat.of (D.unop : Type u))).inv ≫
      f.hom.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (C.unop : Type u))).hom
  have hg : Spec.map g = f.hom.left :=
    AffineIndEtale.spec_conjugate_appTop f.hom.left
  have he : CommRingCat.ofHom (algebraMap Γ(S, ⊤) D.unop) ≫ g =
      CommRingCat.ofHom (algebraMap Γ(S, ⊤) C.unop) := by
    apply Spec.map_injective
    apply (cancel_mono S.isoSpec.inv).mp
    rw [Spec.map_comp]
    change Spec.map g ≫ specHom S D.unop = specHom S C.unop
    rw [hg]
    exact MorphismProperty.Over.w f.hom
  exact congrArg (fun k : Γ(S, ⊤) ⟶ CommRingCat.of (C.unop : Type u) => k r) he

/-- Global sections conjugated by the canonical spectrum comparisons give a morphism
of opposite ind-étale algebras. -/
private def AffineIndEtale.ofIndEtalePreimage (S : Scheme.{u}) [IsAffine S]
    {C D : (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ}
    (f : (ofIndEtale S).obj C ⟶ (ofIndEtale S).obj D) : C ⟶ D :=
  (CommAlgCat.IndEtale.ofHom D.unop.property C.unop.property
    { ((Scheme.ΓSpecIso (CommRingCat.of (D.unop : Type u))).inv ≫
        f.hom.left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (C.unop : Type u))).hom).hom with
      commutes' := ofIndEtalePreimage_commutes S f }).op

/-- Taking spectra of the conjugated global-sections morphism recovers the original morphism. -/
private theorem AffineIndEtale.ofIndEtale_map_preimage (S : Scheme.{u}) [IsAffine S]
    {C D : (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ}
    (f : (ofIndEtale S).obj C ⟶ (ofIndEtale S).obj D) :
    (ofIndEtale S).map (ofIndEtalePreimage S f) = f := by
  apply ObjectProperty.hom_ext
  apply MorphismProperty.Over.Hom.ext
  exact AffineIndEtale.spec_conjugate_appTop f.hom.left

/-- Conjugated global sections of a spectrum morphism recover the opposite algebra morphism. -/
private theorem AffineIndEtale.ofIndEtale_preimage_map (S : Scheme.{u}) [IsAffine S]
    {C D : (CommAlgCat.IndEtale.{u} Γ(S, ⊤))ᵒᵖ} (f : C ⟶ D) :
    ofIndEtalePreimage S ((ofIndEtale S).map f) = f := by
  apply Quiver.Hom.unop_inj
  ext x
  have h : (Scheme.ΓSpecIso (CommRingCat.of (D.unop : Type u))).inv ≫
      (Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (C.unop : Type u))).hom =
      CommRingCat.ofHom f.unop.hom.hom.toRingHom := by simp
  exact congrArg (fun k : CommRingCat.of (D.unop : Type u) ⟶
    CommRingCat.of (C.unop : Type u) => k x) h

end AlgebraicGeometry.Scheme.ProEt

end

end

public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/-- Spectra are fully faithful on opposite ind-étale algebras, with preimages
given by global sections and the canonical global-sections comparison. -/
def AffineIndEtale.ofIndEtaleFullyFaithful (S : Scheme.{u}) [IsAffine S] :
    (AffineIndEtale.ofIndEtale S).FullyFaithful where
  preimage := by exact AffineIndEtale.ofIndEtalePreimage S
  map_preimage := by exact AffineIndEtale.ofIndEtale_map_preimage S
  preimage_map := by exact AffineIndEtale.ofIndEtale_preimage_map S

end AlgebraicGeometry.Scheme.ProEt
