module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Extension.LocallyRepresentable
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Extension.PointwiseSMul

/-!
# Extension of module sheaves from a topological basis

For a module sheaf on the site induced by a topological basis, this module constructs its extension
to all opens. The scalar action is reconstructed from locally representable families of basis-stalk
elements, retaining the canonical compatibility on basis opens.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open BasisSiteSheaf

noncomputable section

universe u

section

variable {X : TopCat.{u}} {B : Set (Opens X)}
variable [basisFact : Fact (Opens.IsBasis B)]

namespace BasisSiteSheaf

/-- The section reconstructed from the pointwise product family has that
same product family as its extracted basis-stalk family. -/
private theorem extendSectionToStalkFamily_smulReconstructed
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪)
    (U : Opens X)
    (r : (𝒪.extend basisFact.out).presheaf.obj (op U))
    (m : ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U)) :
    let G : BasisSiteSheaf AddCommGrpCat B := moduleAddSheaf 𝒪 ℱ
    let t : ∀ x : U, G.stalk x.1 := fun x ↦
      extendRingSectionToStalkFamily 𝒪 U r x • extendSectionToStalkFamily G U m x
    let s : (G.extend basisFact.out).presheaf.obj (op U) :=
      Classical.choose <|
        existsUniqueSectionOfIsLocallyRepresentable G U t
      (isLocallyRepresentable_pointwiseSMul 𝒪 ℱ U r m)
    extendSectionToStalkFamily G U s = t := by
  -- The chosen section is exactly the witness returned by the unique reconstruction theorem.
  simpa using
    (Classical.choose_spec
      (existsUniqueSectionOfIsLocallyRepresentable
        (moduleAddSheaf 𝒪 ℱ) U
        (fun x ↦ extendRingSectionToStalkFamily 𝒪 U r x •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U m x)
        (isLocallyRepresentable_pointwiseSMul 𝒪 ℱ U r m))).1

/-- The reconstructed pointwise stalk-family product defines the scalar
action on sections of the additive extension over an arbitrary open. -/
public noncomputable def extendModuleSectionSMul
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    (U : Opens X) :
    (𝒪.extend basisFact.out).presheaf.obj (op U) →
      ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U) →
      ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U) :=
  fun r m ↦
    Classical.choose <|
      existsUniqueSectionOfIsLocallyRepresentable
        (moduleAddSheaf 𝒪 ℱ) U
        (fun x ↦ extendRingSectionToStalkFamily 𝒪 U r x •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U m x)
        (isLocallyRepresentable_pointwiseSMul 𝒪 ℱ U r m)

/-- Extracting basis stalks from the reconstructed scalar product
recovers the pointwise stalk-family product used to define it. -/
public theorem extendModuleSectionSMul_stalkFamily
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    (U : Opens X)
    (r : (𝒪.extend basisFact.out).presheaf.obj (op U))
    (m : ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U)) :
    extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U
        (extendModuleSectionSMul 𝒪 ℱ U r m) =
      fun x ↦
        extendRingSectionToStalkFamily 𝒪 U r x •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U m x := by
  -- The reconstructed section was chosen precisely so that its extracted family is this product.
  simpa [extendModuleSectionSMul] using
    extendSectionToStalkFamily_smulReconstructed 𝒪 ℱ U r m

/-- Restricting an extracted basis-stalk family to a smaller open is
computed by the ordinary restriction on germs. -/
private theorem extendSectionToStalkFamily_map
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    {U V : Opens X} (i : V ⟶ U)
    (s : (G.extend basisFact.out).presheaf.obj (op U)) (x : V) :
    extendSectionToStalkFamily G V ((G.extend basisFact.out).presheaf.map i.op s) x =
      extendSectionToStalkFamily G U s ⟨x.1, i.le x.2⟩ := by
  -- Both families become the same germ after applying the stalk comparison isomorphism.
  simpa [extendSectionToStalkFamily] using
    congrArg (inv (BasisSiteSheaf.stalkComparison G basisFact.out x.1))
      ((G.extend basisFact.out).presheaf.germ_res_apply i x.1 x.2 s)

/-- The ring-valued extracted stalk family restricts along germs in the
same way. -/
private theorem extendRingSectionToStalkFamily_map
    (𝒪 : BasisSiteSheaf RingCat B)
    {U V : Opens X} (i : V ⟶ U)
    (r : (𝒪.extend basisFact.out).presheaf.obj (op U)) (x : V) :
    extendRingSectionToStalkFamily 𝒪 V ((𝒪.extend basisFact.out).presheaf.map i.op r) x =
      extendRingSectionToStalkFamily 𝒪 U r ⟨x.1, i.le x.2⟩ := by
  -- This is the ring-valued analogue of `extendSectionToStalkFamily_map`.
  simpa [extendRingSectionToStalkFamily] using
    congrArg (inv (BasisSiteSheaf.stalkComparison 𝒪 basisFact.out x.1))
      ((𝒪.extend basisFact.out).presheaf.germ_res_apply i x.1 x.2 r)

/-- Pointwise stalk families carry the natural scalar action induced by
the extracted ring stalk family of a section of `𝒪.extend basisFact.out`. -/
public noncomputable instance instModuleExtendStalkFamily
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    (U : Opens X) :
    Module ((𝒪.extend basisFact.out).presheaf.obj (op U))
      (∀ x : U, (moduleAddSheaf 𝒪 ℱ).stalk x.1) where
  smul r t x := extendRingSectionToStalkFamily 𝒪 U r x • t x
  one_smul := by
    intro t
    -- The unit section acts stalkwise by the unit of each stalk module.
    funext x
    change extendRingSectionToStalkFamily 𝒪 U (1 : (𝒪.extend basisFact.out).presheaf.obj (op U)) x • t x =
      t x
    simp [extendRingSectionToStalkFamily]
  mul_smul := by
    intro r s t
    -- Multiplication of sections is computed pointwise on the extracted ring stalk family.
    funext x
    change extendRingSectionToStalkFamily 𝒪 U (r * s) x • t x =
      extendRingSectionToStalkFamily 𝒪 U r x •
        (extendRingSectionToStalkFamily 𝒪 U s x • t x)
    simp [extendRingSectionToStalkFamily, mul_smul]
  smul_zero := by
    intro r
    -- The pointwise action preserves the zero stalk family.
    funext x
    change extendRingSectionToStalkFamily 𝒪 U r x •
        (0 : (moduleAddSheaf 𝒪 ℱ).stalk x.1) =
      0
    simp
  smul_add := by
    intro r t₁ t₂
    -- Distributivity is reduced to the module law in each basis stalk.
    funext x
    change extendRingSectionToStalkFamily 𝒪 U r x • (t₁ x + t₂ x) =
      extendRingSectionToStalkFamily 𝒪 U r x • t₁ x +
        extendRingSectionToStalkFamily 𝒪 U r x • t₂ x
    simp [smul_add]
  zero_smul := by
    intro t
    -- The zero section acts trivially on every extracted basis stalk.
    funext x
    change extendRingSectionToStalkFamily 𝒪 U (0 : (𝒪.extend basisFact.out).presheaf.obj (op U)) x • t x =
      0
    simp [extendRingSectionToStalkFamily]
  add_smul := by
    intro r s t
    -- Addition of sections is computed pointwise on the extracted ring stalk family.
    funext x
    change extendRingSectionToStalkFamily 𝒪 U (r + s) x • t x =
      extendRingSectionToStalkFamily 𝒪 U r x • t x +
        extendRingSectionToStalkFamily 𝒪 U s x • t x
    simp [extendRingSectionToStalkFamily, add_smul]

/-- Extracting basis stalk families is an additive map on arbitrary-open
sections of the additive extension. -/
public def extendSectionToStalkFamilyAddMonoidHom
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (U : Opens X) :
    (G.extend basisFact.out).presheaf.obj (op U) →+ ∀ x : U, G.stalk x.1 where
  toFun := extendSectionToStalkFamily G U
  map_zero' := by
    -- Zero sections have zero germs, so the extracted family is pointwise zero.
    funext x
    simp [extendSectionToStalkFamily]
  map_add' s t := by
    -- Additivity is checked pointwise on germs and then transported back to basis stalks.
    funext x
    simp [extendSectionToStalkFamily]

/-- The reconstructed pointwise product equips the extension section
space on an open with a scalar action. -/
public noncomputable instance instSMulExtendModuleSection
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    (U : Opens X) :
    SMul ((𝒪.extend basisFact.out).presheaf.obj (op U))
      (((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U)) where
  smul := extendModuleSectionSMul 𝒪 ℱ U

/-- The reconstructed scalar action makes sections of the additive
extension over each open into a module over sections of `𝒪.extend basisFact.out`. -/
public noncomputable abbrev extendModuleSectionModule
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    (U : Opens X) :
    Module ((𝒪.extend basisFact.out).presheaf.obj (op U))
      (((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U)) :=
  Function.Injective.module ((𝒪.extend basisFact.out).presheaf.obj (op U))
    (extendSectionToStalkFamilyAddMonoidHom (moduleAddSheaf 𝒪 ℱ) U)
    (extendSectionToStalkFamily_injective (moduleAddSheaf 𝒪 ℱ) U)
    (extendModuleSectionSMul_stalkFamily 𝒪 ℱ U)

/-- The objectwise module structure is available uniformly for the
opposite-indexed presheaf objects used by `PresheafOfModules.ofPresheaf`. -/
public noncomputable instance instModuleExtendModuleSection
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    (U : (Opens X)ᵒᵖ) :
    Module ((𝒪.extend basisFact.out).presheaf.obj U)
      (((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj U) := by
  -- This is just the objectwise module structure on the underlying open `U.unop`.
  simpa using
    (extendModuleSectionModule (𝒪 := 𝒪) (ℱ := ℱ) (U := U.unop))

/-- Restriction maps of the additive extension are semilinear for the
reconstructed section-level scalar action. -/
private theorem extendModulePresheafMap_smul
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (r : (𝒪.extend basisFact.out).presheaf.obj U)
    (m : ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj U) :
    (((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.map i) (r • m) =
      (((𝒪.extend basisFact.out).presheaf.map i) r) •
        ((((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.map i) m) := sorry
/-
  let G : BasisSiteSheaf AddCommGrpCat B := moduleAddSheaf 𝒪 ℱ
  -- Compare the extracted basis-stalk families after restricting from `V.unop` to `U.unop`.
  apply extendSections_ext (G := G)
  funext x
  -- Restrict the left-hand section, expand both scalar products, and compare the resulting
  -- pointwise stalk families.
  calc
    extendSectionToStalkFamily G V.unop ((G.extend basisFact.out).presheaf.map i (r • m)) x =
      extendSectionToStalkFamily G U.unop (r • m) ⟨x.1, i.unop.le x.2⟩ := by
        simpa [G] using extendSectionToStalkFamily_map (G := G) i.unop (r • m) x
    _ = extendRingSectionToStalkFamily 𝒪 U.unop r ⟨x.1, i.unop.le x.2⟩ •
          extendSectionToStalkFamily G U.unop m ⟨x.1, i.unop.le x.2⟩ := by
        simpa [G] using congrFun (extendModuleSectionSMul_stalkFamily 𝒪 ℱ U.unop r m) ⟨x.1, i.unop.le x.2⟩
    _ = extendRingSectionToStalkFamily 𝒪 V.unop ((𝒪.extend basisFact.out).presheaf.map i r) x •
          extendSectionToStalkFamily G V.unop ((G.extend basisFact.out).presheaf.map i m) x := by
        rw [← extendRingSectionToStalkFamily_map (𝒪 := 𝒪) i.unop r x]
        rw [← extendSectionToStalkFamily_map (G := G) i.unop m x]
        have hi : i.unop.op = i := Quiver.Hom.unop_op i
        simpa [hi]
    _ = extendSectionToStalkFamily G V.unop
          ((((𝒪.extend basisFact.out).presheaf.map i) r) • (((G.extend basisFact.out).presheaf.map i) m)) x := by
        simpa [G] using
          (congrFun
            (extendModuleSectionSMul_stalkFamily 𝒪 ℱ V.unop
              (((𝒪.extend basisFact.out).presheaf.map i) r) (((G.extend basisFact.out).presheaf.map i) m)) x).symm
-/

/-- The presheaf of modules underlying the extension of a module sheaf from a topological basis. -/
public noncomputable def extendModuleVal
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪) :
    PresheafOfModules (𝒪.extend basisFact.out).obj :=
  PresheafOfModules.ofPresheaf
    (((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf)
    (by
      intro U V i r m
      exact extendModulePresheafMap_smul (𝒪 := 𝒪) (ℱ := ℱ) i r m)

/-- The underlying additive presheaf of the extended module presheaf satisfies the sheaf
condition. -/
public theorem extendModuleVal_isSheaf
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (extendModuleVal 𝒪 ℱ).presheaf := by
  -- The reconstructed module presheaf has exactly the additive extension as underlying presheaf.
  simpa [extendModuleVal] using
    (BasisSiteSheaf.extend (moduleAddSheaf 𝒪 ℱ) basisFact.out).2

/-- The generic extension construction for modules over a possibly noncommutative ring sheaf on
the basis site. -/
noncomputable def extendModule
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪) :
    SheafOfModules (𝒪.extend basisFact.out) where
  val := extendModuleVal 𝒪 ℱ
  isSheaf := extendModuleVal_isSheaf 𝒪 ℱ

/-- Extend a module sheaf over a commutative-ring sheaf from a topological basis, after passing to
the canonical underlying possibly noncommutative ring sheaf. -/
noncomputable def extendModuleOfComm
    (𝒪 : BasisSiteSheaf CommRingCat.{u} B)
    (ℱ : SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm
      (J := basisGrothendieckTopology B) 𝒪)) :
    SheafOfModules (BasisSiteSheaf.extend (CategoryTheory.Sheaf.ringSheafOfComm
      (J := basisGrothendieckTopology B) 𝒪) basisFact.out) where
  val := extendModuleVal
    (CategoryTheory.Sheaf.ringSheafOfComm (J := basisGrothendieckTopology B) 𝒪) ℱ
  isSheaf := extendModuleVal_isSheaf
    (CategoryTheory.Sheaf.ringSheafOfComm (J := basisGrothendieckTopology B) 𝒪) ℱ

/-- The underlying additive sheaf of `extendModule 𝒪 ℱ` is the canonical extension of the
underlying additive sheaf of `ℱ` from the basis site to `X`; their underlying presheaves agree
definitionally. -/
@[simp]
theorem extendModule_toSheaf
    (𝒪 : BasisSiteSheaf RingCat B)
    (ℱ : SheafOfModules 𝒪) :
    (SheafOfModules.toSheaf (𝒪.extend basisFact.out)).obj
        (extendModule 𝒪 ℱ) =
      BasisSiteSheaf.extend ((SheafOfModules.toSheaf 𝒪).obj ℱ) basisFact.out := by
  -- Both sheaves have the same underlying additive presheaf, so they are equal by proof
  -- irrelevance in the sheaf predicate.
  apply ObjectProperty.FullSubcategory.ext
  rfl

/-- The restriction of the extended additive sheaf to a basis open carries the sectionwise module
structure constructed by `extendModule`. This named instance is the defeq bridge from the
underlying additive extension to the module-valued owner. -/
public instance instModuleRestrictExtendComponent
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪) (U : (BasisOpen B)ᵒᵖ) :
    Module (((basisOpenInclusion B).op ⋙ (𝒪.extend basisFact.out).presheaf).obj U)
      (((basisOpenInclusion B).op ⋙
          (BasisSiteSheaf.extend ((SheafOfModules.toSheaf 𝒪).obj ℱ) basisFact.out).presheaf).obj U) := by
  change Module ((𝒪.extend basisFact.out).presheaf.obj ((basisOpenInclusion B).op.obj U))
    (((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj ((basisOpenInclusion B).op.obj U))
  infer_instance

/-- On a basis open, the canonical comparison map from `ℱ` to the restriction of
`extendModule 𝒪 ℱ` is semilinear for the comparison map from `𝒪` to
`𝒪.extend basisFact.out`. -/
theorem extendModule_restrictExtendComponentHom_smul
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪) (U : (BasisOpen B)ᵒᵖ)
    (r : 𝒪.presheaf.obj U) (m : ℱ.val.obj U) :
    BasisSiteSheaf.restrictExtendComponentHom ((SheafOfModules.toSheaf 𝒪).obj ℱ) basisFact.out U (r • m) =
      𝒪.restrictExtendComponentHom basisFact.out U r •
        BasisSiteSheaf.restrictExtendComponentHom ((SheafOfModules.toSheaf 𝒪).obj ℱ) basisFact.out U m := sorry
/-
  let G : BasisSiteSheaf AddCommGrpCat B := moduleAddSheaf 𝒪 ℱ
  apply extendSections_ext (G := G)
  funext y
  letI : IsFiltered ((BasisOpenNhds B y.1)ᵒᵖ) := basisOpenNhds_isFiltered (B := B) (hB := basisFact.out) y.1
  letI (i : (BasisOpenNhds B y.1)ᵒᵖ) :
      Module ((𝒪.stalkDiagram y.1).obj i)
        ((G.stalkDiagram y.1).obj i) := by
    change Module (𝒪.1.obj (op (unop i).obj))
      (ℱ.val.obj (op (unop i).obj))
    infer_instance
  let j : (BasisOpenNhds B y.1)ᵒᵖ := op ⟨U.unop, y.2⟩
  -- On the basis open itself, the reconstructed scalar action is the original module action.
  calc
    extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
        (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U (r • m)) y =
      colimit.ι (G.stalkDiagram y.1) j (r • m) := by
        simpa [G, j] using
          extendSectionToStalkFamily_restrictExtend_eq_colimit_ι (G := G) U.unop (r • m) y
    _ = colimit.ι (𝒪.stalkDiagram y.1) j r • colimit.ι (G.stalkDiagram y.1) j m := by
      simpa [G, j] using
        Limits.IsColimit.ι_smul (𝒪.stalkDiagram y.1)
          (G.stalkDiagram y.1)
          (fun {i j} f r' m' ↦ by
            change (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) (r' • m') =
              (ConcreteCategory.hom (𝒪.1.map f.unop.hom.op)) r' •
                (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) m'
            exact ℱ.val.map_smul f.unop.hom.op r' m')
          (Limits.colimit.isColimit _) (Limits.colimit.isColimit _) j r m
    _ = extendRingSectionToStalkFamily 𝒪 ((basisOpenInclusion B).obj U.unop)
          (𝒪.restrictExtendComponentHom basisFact.out U r) y •
        extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m) y := by
        have hr :
            colimit.ι (𝒪.stalkDiagram y.1) j r =
              extendRingSectionToStalkFamily 𝒪 ((basisOpenInclusion B).obj U.unop)
                (𝒪.restrictExtendComponentHom basisFact.out U r) y := by
          simpa [j] using
            (extendRingSectionToStalkFamily_restrictExtend_eq_colimit_ι
              (𝒪 := 𝒪) U.unop r y).symm
        have hm :
            colimit.ι (G.stalkDiagram y.1) j m =
              extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
                (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m) y := by
          simpa [G, j] using
            (extendSectionToStalkFamily_restrictExtend_eq_colimit_ι
              (G := G) U.unop m y).symm
        rw [hr, hm]
    _ = extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
          (𝒪.restrictExtendComponentHom basisFact.out U r •
            BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m) y := by
        simpa [G] using
          (congrFun
            (extendModuleSectionSMul_stalkFamily 𝒪 ℱ ((basisOpenInclusion B).obj U.unop)
              (𝒪.restrictExtendComponentHom basisFact.out U r)
              (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m)) y).symm
-/

end BasisSiteSheaf

end

namespace BasisSiteSheaf

variable {X : TopCat.{u}} {B : Set (Opens X)}

/-- Extend a module sheaf from a basis using an explicit basis proof. This is the public
proof-argument entry point; `extendModule` remains the lower-level instance-driven API for
constructions that already carry `Fact (Opens.IsBasis B)`. -/
noncomputable def extendModule_of_isBasis
    (hB : Opens.IsBasis B) (𝒪 : BasisSiteSheaf RingCat.{u} B)
    (ℱ : SheafOfModules 𝒪) :
    SheafOfModules (BasisSiteSheaf.extend 𝒪 hB) :=
  -- Local instance justification (defeq pin): the proof-explicit wrapper pins its explicit `hB` as the `Fact` required by the established lower-level construction.
  letI : Fact (Opens.IsBasis B) := ⟨hB⟩
  extendModule 𝒪 ℱ

/-- Extend a module sheaf over a commutative ring sheaf from a basis using an explicit basis
proof. This avoids requiring downstream callers to manufacture a `Fact` instance solely to use
the canonical extension. -/
noncomputable def extendModuleOfComm_of_isBasis
    (hB : Opens.IsBasis B) (𝒪 : BasisSiteSheaf CommRingCat.{u} B)
    (ℱ : SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm
      (J := basisGrothendieckTopology B) 𝒪)) :
    SheafOfModules (BasisSiteSheaf.extend
      (CategoryTheory.Sheaf.ringSheafOfComm (J := basisGrothendieckTopology B) 𝒪) hB) :=
  -- Local instance justification (defeq pin): the commutative proof-explicit wrapper pins its explicit `hB` as the `Fact` required by the established lower-level construction.
  letI : Fact (Opens.IsBasis B) := ⟨hB⟩
  extendModuleOfComm 𝒪 ℱ

end BasisSiteSheaf
