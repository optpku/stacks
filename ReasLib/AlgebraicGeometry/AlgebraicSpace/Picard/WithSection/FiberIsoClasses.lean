module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.WithSection.IsoClasses
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Relative

/-!
# Natural classification of rigidified Picard fibre classes

Over `Sch/B`, restriction in the kernel of section pullback is actual Picard
pullback along the fibre map. Geometric pullback of a rigidified line gives a
cleavage. The generic fibre-class presheaf is reused, and its choice-independent
restriction is compared with this cleavage after passing to isomorphism classes.
The classification also needs no structure-pushforward hypothesis: different
rigidifications are related by scaling with the pullback of a base unit.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard.WithSection

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- Pull back the line and its rigidification using the geometric unit and
composition comparisons. No representative of an isomorphism class is selected. -/
def pullbackObject {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    (x : Obj f σ hσ) {τ : CohStack.SchemesOver B} (h : τ ⟶ x.toPicard.σ) :
    Obj f σ hσ :=
  letI := x.toPicard.invertible
  ofLine τ ((Modules.pullback (CohStack.fiberMap f h)).obj x.toPicard.line)
    ((Modules.PullbackTensor.unitIso ((ofOverFunctor S).map h.left)).symm ≪≫
      (Modules.pullback ((ofOverFunctor S).map h.left)).mapIso x.trivialization ≪≫
      (sectionPullbackCompat f σ hσ h).app x.toPicard.line)

/-- The identity comparison of the pulled-back line respects the pulled-back rigidification. -/
theorem pullbackObject_trivialization_compat {f : X ⟶ B} {σ : B ⟶ X}
    {hσ : σ ≫ f = 𝟙 B} (x : Obj f σ hσ)
    {τ : CohStack.SchemesOver B} (h : τ ⟶ x.toPicard.σ) :
    pulledTrivializationHom (Picard.homMk (x := (pullbackObject x h).toPicard)
      (y := x.toPicard) h (Iso.refl _)) =
    baseTrivializationHom (Picard.homMk (x := (pullbackObject x h).toPicard)
      (y := x.toPicard) h (Iso.refl _)) := sorry

/-- The geometric pullback arrow has base map `h` and identity line comparison. -/
def pullbackHom {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    (x : Obj f σ hσ) {τ : CohStack.SchemesOver B} (h : τ ⟶ x.toPicard.σ) :
    pullbackObject x h ⟶ x :=
  homMk (Picard.homMk h (Iso.refl _)) (pullbackObject_trivialization_compat x h)

/-- The specified geometric arrow has the cartesian universal property. -/
theorem pullbackHom_isStronglyCartesian {f : X ⟶ B} {σ : B ⟶ X}
    {hσ : σ ≫ f = 𝟙 B} (x : Obj f σ hσ)
    {τ : CohStack.SchemesOver B} (h : τ ⟶ x.toPicard.σ) :
    (toSchemesOver f σ hσ).IsStronglyCartesian h (pullbackHom x h) := sorry

/-- The geometric cleavage has the actual pulled-back module as its source. -/
def geometricCleavage (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    (toSchemesOver f σ hσ).Cleavage where
  lift {x} {_} h :=
    { source := pullbackObject x h
      hom := pullbackHom x h
      isStronglyCartesian := pullbackHom_isStronglyCartesian x h }

/-- The generic fibre-class presheaf with the actual geometric lift objects.
This entrance does not select a cleavage again from a fibredness proposition. -/
def fiberClassPresheaf (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    (CohStack.SchemesOver B)ᵒᵖ ⥤ Type (u + 1) :=
  Functor.fiberIsoClassPresheaf.ofCleavage (toSchemesOver f σ hσ)
    (geometricCleavage f σ hσ)

/-- Section pullback commutes with Picard pullback along every test morphism. -/
theorem sectionPicard_naturality (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    {τ ρ : CohStack.SchemesOver B} (h : τ ⟶ ρ) (c : (CohStack.fiber f ρ).PicardGroup) :
    sectionPicard f σ hσ τ (picardPullback (CohStack.fiberMap f h) c) =
      picardPullback ((ofOverFunctor S).map h.left) (sectionPicard f σ hσ ρ c) := by
  let eval : ((CohStack.fiber f ρ).PicardGroup →+ (ofOver τ.left).PicardGroup) →
      (ofOver τ.left).PicardGroup := fun k ↦ k c
  have e := congrArg (fun k ↦ picardPullback k c)
    (sectionFiber_comp_fiberMap f σ hσ h)
  exact (congrArg eval (picardPullback_comp
    (sectionFiber f σ hσ τ) (CohStack.fiberMap f h))).symm.trans
      (e.trans (congrArg eval (picardPullback_comp
        ((ofOverFunctor S).map h.left) (sectionFiber f σ hσ ρ))))

/-- Restriction of a kernel class is the actual Picard pullback of its class. -/
def kernelRestriction (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    {τ ρ : CohStack.SchemesOver B} (h : τ ⟶ ρ) :
    (sectionPicard f σ hσ ρ).ker → (sectionPicard f σ hσ τ).ker :=
  fun c ↦ ⟨picardPullback (CohStack.fiberMap f h) c.val, by
    change sectionPicard f σ hσ τ (picardPullback (CohStack.fiberMap f h) c.val) = 0
    exact (sectionPicard_naturality f σ hσ h c.val).trans
      ((congrArg (picardPullback ((ofOverFunctor S).map h.left)) c.property).trans
        (map_zero (picardPullback ((ofOverFunctor S).map h.left))))⟩

/-- The kernel presheaf on the same base `Sch/B` as the rigidified Picard projection. -/
def kernelPresheaf (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    (CohStack.SchemesOver B)ᵒᵖ ⥤ Type (u + 1) where
  obj τ := (sectionPicard f σ hσ τ.unop).ker
  map h := TypeCat.ofHom (kernelRestriction f σ hσ h.unop)
  map_id τ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change picardPullback (CohStack.fiberMap f (𝟙 τ.unop)) c.val = c.val
    exact (congrArg (fun g ↦ picardPullback g c.val)
      (CohStack.fiberMap_id_eq f τ.unop)).trans
        (congrArg (fun p : (CohStack.fiber f τ.unop).PicardGroup →+
            (CohStack.fiber f τ.unop).PicardGroup ↦ p c.val)
          (picardPullback_id (X := CohStack.fiber f τ.unop)))
  map_comp {τ ρ υ} h k := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change picardPullback (CohStack.fiberMap f (k.unop ≫ h.unop)) c.val =
      picardPullback (CohStack.fiberMap f k.unop)
        (picardPullback (CohStack.fiberMap f h.unop) c.val)
    exact (congrArg (fun g ↦ picardPullback g c.val)
      (CohStack.fiberMap_comp_eq f k.unop h.unop)).trans
        (congrArg (fun p : (CohStack.fiber f τ.unop).PicardGroup →+
            (CohStack.fiber f υ.unop).PicardGroup ↦ p c.val)
          (picardPullback_comp (CohStack.fiberMap f k.unop)
            (CohStack.fiberMap f h.unop)))

/- The inclusion of the section kernel into the relative Picard presheaf is
   the subtype projection.  Keeping this as a natural transformation makes
   the later sheaf comparison use the actual sheafification functor. -/
def kernelPresheafToRelative (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    kernelPresheaf f σ hσ ⟶ AlgebraicGeometry.AlgebraicSpace.RelativePicard.presheaf f where
  app τ := TypeCat.ofHom (fun c ↦ c.val)
  naturality := by
    intro τ ρ h
    apply ConcreteCategory.hom_ext
    intro c
    rfl

@[simp]
theorem kernelPresheafToRelative_app (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : CohStack.SchemesOver B) (c : (sectionPicard f σ hσ τ).ker) :
    (kernelPresheafToRelative f σ hσ).app (op τ) c = c.val := rfl

/- The two presheaves are sheafified on the same fppf site. -/
def kernelSheaf (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    Sheaf (SchemesOver.fppfTopology B) (Type (u + 1)) :=
  (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).obj
    (kernelPresheaf f σ hσ)

def fiberClassSheaf (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    Sheaf (SchemesOver.fppfTopology B) (Type (u + 1)) :=
  (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).obj
    (fiberClassPresheaf f σ hσ)

/-- Restriction retains exactly the preceding explicit Picard pullback construction. -/
@[simp]
theorem kernelPresheaf_map_val (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    {τ ρ : CohStack.SchemesOver B} (h : τ ⟶ ρ) (c : (sectionPicard f σ hσ ρ).ker) :
    ((kernelPresheaf f σ hσ).map h.op c).val =
      picardPullback (CohStack.fiberMap f h) c.val := rfl

/-- The class of the geometric pullback is the restriction of the actual class.
This concerns classes only, and imposes no natural choice of representatives. -/
theorem fiberKernelClass_pullback (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    {τ ρ : CohStack.SchemesOver B} (h : τ ⟶ ρ)
    (x : (toSchemesOver f σ hσ).Fiber ρ) :
    fiberKernelClass ((geometricCleavage f σ hσ).reindexObj h x) =
      kernelRestriction f σ hσ h (fiberKernelClass x) := by
  rcases x with ⟨x, rfl⟩
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  change toSkeleton ((Modules.pullback (CohStack.fiberMap f h)).obj x.toPicard.line) =
    toSkeleton ((Modules.pullback (CohStack.fiberMap f h)).obj
      (PicardGroup.repr (picardClassOfObj x.toPicard)))
  exact congr_toSkeleton_of_iso
    ((Modules.pullback (CohStack.fiberMap f h)).mapIso
      (fromSkeletonToSkeletonIso x.toPicard.line)).symm

/-- The descended class maps commute with every morphism of test schemes. -/
theorem fiberKernelClassMap_naturality (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    {τ ρ : CohStack.SchemesOver B} (h : τ ⟶ ρ)
    (q : isomorphismClasses.obj (Cat.of ((toSchemesOver f σ hσ).Fiber ρ))) :
    fiberKernelClassMap f σ hσ τ
        ((fiberClassPresheaf f σ hσ).map h.op q) =
      kernelRestriction f σ hσ h (fiberKernelClassMap f σ hσ ρ q) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact fiberKernelClass_pullback f σ hσ h x

/-- The natural classification uses the generic fibre-class presheaf and the
specified pointwise class map and inverse. -/
def fiberIsoClassNatIso (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    : fiberClassPresheaf f σ hσ ≅ kernelPresheaf f σ hσ :=
  NatIso.ofComponents (fun τ ↦ (fiberKernelClassEquiv f σ hσ τ.unop).toIso)
    (fun h ↦ by
      apply ConcreteCategory.hom_ext
      intro q
      exact fiberKernelClassMap_naturality f σ hσ h.unop q)

/- The pointwise classification is transported by the genuine sheafification
   functor; no second cleavage or representative choice is introduced. -/
def fiberClassSheafKernelIso (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    fiberClassSheaf f σ hσ ≅ kernelSheaf f σ hσ :=
  (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).mapIso
    (fiberIsoClassNatIso f σ hσ)

/-- The forward component is the actual pointwise line-class map. -/
@[simp]
theorem fiberIsoClassNatIso_hom_app_mk (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    {τ : CohStack.SchemesOver B}
    (x : (toSchemesOver f σ hσ).Fiber τ) :
    (fiberIsoClassNatIso f σ hσ).hom.app (op τ) (Quotient.mk _ x) =
      fiberKernelClass x := rfl

/-- The inverse component uses exactly the existing kernel representative construction. -/
@[simp]
theorem fiberIsoClassNatIso_inv_app (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : CohStack.SchemesOver B)
    (c : (sectionPicard f σ hσ τ).ker) :
    (fiberIsoClassNatIso f σ hσ).inv.app (op τ) c =
      Quotient.mk _ (fiberOfKernelClass c) := rfl

/-- The natural classification restricts to the pointwise classification of
0D2B, retaining the original map from the test scheme to the base. -/
theorem fiberIsoClassNatIso_pointwise (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [Hom.IsIsoBaseChangeStructurePushforward f] {τ : CohStack.SchemesOver B}
    (x : (toSchemesOver f σ hσ).Fiber τ) :
    isoClassEquiv f σ hσ τ.left (Quotient.mk _ (fiberToOverFiber x)) =
      ⟨τ.hom, (fiberIsoClassNatIso f σ hσ).hom.app (op τ) (Quotient.mk _ x)⟩ := by
  rw [isoClassEquiv_apply, fiberIsoClassNatIso_hom_app_mk]
  exact fiberKernelClass_pointwise x

end AlgebraicGeometry.AlgebraicSpace.Picard.WithSection
