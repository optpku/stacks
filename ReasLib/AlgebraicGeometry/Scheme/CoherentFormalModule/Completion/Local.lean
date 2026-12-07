module

public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Category
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Distance
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.AdicCompletion.CompleteModule

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The inverse system of stalk modules of a coherent formal module at a point of `U`. -/
abbrev stalkSystem (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    SequentialInverseSystem (ModuleCat ((S.U.toScheme).presheaf.stalk y)) :=
  F.obj ⋙ (SheafOfModules.isCoherent (S.U.toScheme).ringCatSheaf).ι ⋙
    (S.U.toScheme).toRingedSpace.stalkModuleFunctor y

/-- The defining expression for the inverse system of completed-stalk stages. -/
theorem stalkSystem_def (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    stalkSystem S F y =
      F.obj ⋙ (SheafOfModules.isCoherent (S.U.toScheme).ringCatSheaf).ι ⋙
        (S.U.toScheme).toRingedSpace.stalkModuleFunctor y := rfl

/-- The stalk of a coherent formal module, obtained as the inverse limit of its stage stalks. -/
noncomputable def stalkLimit (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    ModuleCat ((S.U.toScheme).presheaf.stalk y) :=
  limit (stalkSystem S F y)

/-- The inverse-limit description of `stalkLimit`. -/
theorem stalkLimit_def (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    stalkLimit S F y = limit (stalkSystem S F y) := rfl

/-- The canonical map from `A` to the local ring of `U` at `y`. -/
noncomputable def localRingMap (S : AffineAlgebraizationSetup A) (y : S.U) :
    A →+* (S.U.toScheme).presheaf.stalk y :=
  ((S.U.toScheme).presheaf.germ ⊤ y (Set.mem_univ y)).hom.comp
    (Scheme.Hom.sectionsMap S.U.ι ⊤)

/-- The local-ring map is induced by restriction to `U` followed by the germ at `y`. -/
theorem localRingMap_def (S : AffineAlgebraizationSetup A) (y : S.U) :
    localRingMap S y =
      ((S.U.toScheme).presheaf.germ ⊤ y (Set.mem_univ y)).hom.comp
        (Scheme.Hom.sectionsMap S.U.ι ⊤) := rfl

/-- The extension of the defining ideal `S.I` to the stalk of `U` at `y`. -/
noncomputable def stalkIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    Ideal ((S.U.toScheme).presheaf.stalk y) :=
  S.I.map (localRingMap S y)

/-- The stalk ideal is the image of `S.I` under the canonical local-ring map. -/
theorem stalkIdeal_def (S : AffineAlgebraizationSetup A) (y : S.U) :
    stalkIdeal S y = S.I.map (localRingMap S y) := rfl

/-- The canonical identification of the local rings on `U` and `X` at `y`, used to compare their `I`-adic completions. -/
noncomputable def openStalkRingEquiv (S : AffineAlgebraizationSetup A) (y : S.U) :
    (S.U.toScheme).presheaf.stalk y ≃+* S.X.presheaf.stalk (S.U.ι y) :=
  (S.U.stalkIso y).commRingCatIsoToRingEquiv

/-- The canonical map from `A` to the ambient stalk of `X` at the image of `y`. -/
noncomputable def ambientLocalRingMap (S : AffineAlgebraizationSetup A) (y : S.U) :
    A →+* S.X.presheaf.stalk (S.U.ι y) :=
  (openStalkRingEquiv S y).toRingHom.comp (localRingMap S y)

/-- The extended ideal is preserved by the canonical comparison of the `U`- and `X`-stalks. -/
theorem openStalkRingEquiv_map_stalkIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    (stalkIdeal S y).map (openStalkRingEquiv S y).toRingHom =
      S.I.map (ambientLocalRingMap S y) := by
  exact Ideal.map_map _ _

/-- The `I`-adic completed local ring of `U` at `y`. -/
abbrev completedLocalRing (S : AffineAlgebraizationSetup A) (y : S.U) :=
  AdicCompletion (stalkIdeal S y) ((S.U.toScheme).presheaf.stalk y)

/-- The `I`-adic completion description of `completedLocalRing`. -/
theorem completedLocalRing_def (S : AffineAlgebraizationSetup A) (y : S.U) :
    completedLocalRing S y =
      AdicCompletion (stalkIdeal S y) ((S.U.toScheme).presheaf.stalk y) := rfl

/-- The affine-base section map sends the defining ideal into its restriction to an affine open. -/
private theorem sectionsMap_mem_comap_ideal (S : AffineAlgebraizationSetup A)
    (V : S.U.toScheme.affineOpens) {a : A} (ha : a ∈ S.I) :
    Scheme.Hom.sectionsMap S.U.ι V.1 a ∈
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).ideal V := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  change (S.U.ι.appIso V.1).inv
      (Scheme.Hom.sectionsMap S.U.ι V.1 a) ∈
      (Scheme.idealSheafDataOfIdealOnSpec S.I).ideal
        ⟨S.U.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion S.U.ι⟩
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      S.U.ι.appLE ⊤ V.1 le_top ≫ (S.U.ι.appIso V.1).inv =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        S.X.presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Hom.appLE_appIso_inv]
  rw [show (S.U.ι.appIso V.1).inv (Scheme.Hom.sectionsMap S.U.ι V.1 a) =
      (S.X.presheaf.map (homOfLE le_top).op)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) from
    ConcreteCategory.congr_hom hcomp a]
  apply Ideal.mem_map_of_mem
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) ∈ S.I
  simpa using ha

set_option backward.isDefEq.respectTransparency false in
/-- Each stage stalk is annihilated by the corresponding power of the extended defining ideal. -/
theorem stalkSystem_stage_annihilated (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) (n : ℕ) :
    stalkIdeal S y ^ n • (⊤ : Submodule ((S.U.toScheme).presheaf.stalk y)
      ((stalkSystem S F y).obj (op n))) = ⊥ := by
  apply (Submodule.le_annihilator_iff).mp
  rw [stalkIdeal, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro a ha
  apply Submodule.mem_annihilator.mpr
  intro m _
  let M := (F.obj.obj (op n)).obj
  obtain ⟨W, hyW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
  obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset hyW
  let t : M.val.obj (op V) := M.val.presheaf.map (homOfLE hVW).op s
  have hm : TopCat.Presheaf.germ M.val.presheaf V y hyV t = m := by
    exact (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hVW) y hyV s).trans hs
  rw [← hm]
  have haV : Scheme.Hom.sectionsMap S.U.ι V a ∈
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).ideal ⟨V, hV⟩ ^ n := by
    have hle : S.I.map (Scheme.Hom.sectionsMap S.U.ι V) ≤
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).ideal ⟨V, hV⟩ :=
      Ideal.map_le_iff_le_comap.mpr (fun b hb ↦ sectionsMap_mem_comap_ideal S ⟨V, hV⟩ hb)
    apply (pow_le_pow_left' hle n)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  have hzero : Scheme.Hom.sectionsMap S.U.ι V a • t = 0 := by
    have ht := Submodule.smul_mem_smul haV (Submodule.mem_top (x := t))
    rw [F.property.1 n ⟨V, hV⟩] at ht
    exact ht
  have hmap : (S.U.toScheme.presheaf.germ V y hyV).hom
      (Scheme.Hom.sectionsMap S.U.ι V a) = localRingMap S y a := by
    have hsec : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        S.U.ι.appLE ⊤ ⊤ le_top ≫ S.U.toScheme.presheaf.map (homOfLE le_top).op =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ S.U.ι.appLE ⊤ V le_top := by
      rw [Scheme.Hom.appLE_map]
    change (S.U.toScheme.presheaf.germ V y hyV)
        (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ S.U.ι.appLE ⊤ V le_top).hom a) = _
    rw [← hsec]
    exact S.U.toScheme.presheaf.germ_res_apply (homOfLE le_top) y hyV _
  rw [← hmap]
  calc
    _ = TopCat.Presheaf.germ M.val.presheaf V y hyV
        (Scheme.Hom.sectionsMap S.U.ι V a • t) :=
      (PresheafOfModules.germ_smul (R := S.U.toScheme.presheaf) M.val y V hyV _ t).symm
    _ = 0 := by rw [hzero, map_zero]


/-- The split-retract argument of Stacks Tag `0G1Q`, for natural-number-indexed module systems. -/
private theorem sequentialLimit_isAdicComplete_of_stagewise_annihilated {R : Type u} [CommRing R]
    (F : SequentialInverseSystem (ModuleCat.{u} R)) (I : Ideal R) (hfg : I.FG)
    (hann : ∀ n : ℕ, I ^ n • (⊤ : Submodule R (F.obj (op n))) = ⊥) :
    IsAdicComplete I (limit F : ModuleCat R) := by
  let M := (limit F : ModuleCat R)
  let N := AdicCompletion I M
  have hker (n : ℕ) : I ^ n • (⊤ : Submodule R M) ≤
      LinearMap.ker (limit.π F (op n)).hom := by
    apply Submodule.map_le_iff_le_comap.mp
    rw [Submodule.map_smul'', Submodule.map_top]
    exact (Submodule.smul_mono le_rfl le_top).trans (le_of_eq (hann n))
  let q (i : ℕᵒᵖ) := (I ^ i.unop • (⊤ : Submodule R M)).liftQ
    (limit.π F i).hom (hker i.unop)
  let s : Cone F :=
    { pt := ModuleCat.of R N
      π :=
        { app := fun i ↦ ModuleCat.ofHom ((q i).comp (AdicCompletion.eval I M i.unop))
          naturality := by
            intro i j f
            ext z
            change q j (z.val j.unop) = (F.map f).hom (q i (z.val i.unop))
            rw [← z.prop (show j.unop ≤ i.unop from leOfHom f.unop)]
            refine Quotient.inductionOn (z.val i.unop) (fun x ↦ ?_)
            exact (congrArg (fun g ↦ g.hom x) (limit.w F f)).symm } }
  let f : M →ₗ[R] N := AdicCompletion.of I M
  let g : N →ₗ[R] M := (limit.lift F s).hom
  have hgf (x : M) : g (f x) = x := by
    apply (Types.isLimitEquivSections
      (isLimitOfPreserves (CategoryTheory.forget (ModuleCat.{u} R)) (limit.isLimit F))).injective
    apply Subtype.ext
    funext i
    change (limit.lift F s ≫ limit.π F i).hom (f x) = (limit.π F i).hom x
    rw [limit.lift_π]
    change q i (AdicCompletion.eval I M i.unop (AdicCompletion.of I M x)) =
      (limit.π F i).hom x
    rw [AdicCompletion.eval_of]
    rfl
  have hn := AdicCompletion.isAdicComplete (M := M) hfg
  refine
    { toIsHausdorff := AdicCompletion.of_injective_iff.mp
        (Function.LeftInverse.injective hgf)
      toIsPrecomplete := ?_ }
  constructor
  intro x hx
  have hx' : ∀ {a b : ℕ}, a ≤ b → f (x a) ≡ f (x b)
      [SMOD (I ^ a • (⊤ : Submodule R N))] := by
    intro a b hab
    apply SModEq.mono ?_ ((hx hab).map f)
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  obtain ⟨L, hL⟩ := hn.toIsPrecomplete.prec hx'
  refine ⟨g L, fun k ↦ ?_⟩
  have h : g (f (x k)) ≡ g L [SMOD (I ^ k • (⊤ : Submodule R M))] := by
    apply SModEq.mono ?_ ((hL k).map g)
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  simpa only [hgf] using h

/-- The inverse limit of the stage stalks is complete for the extended ideal in the local ring of `U` at `y`. -/
theorem stalkLimit_isAdicComplete (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    IsAdicComplete (stalkIdeal S y) (stalkLimit S F y) := by
  exact sequentialLimit_isAdicComplete_of_stagewise_annihilated
    (stalkSystem S F y) (stalkIdeal S y)
    (S.I.fg_of_isNoetherianRing.map (localRingMap S y))
    (stalkSystem_stage_annihilated S F y)

/-- The completed stalk is the inverse limit of the stage stalks, equipped with its canonical action by the completed local ring. -/
noncomputable def completedStalk (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    ModuleCat (completedLocalRing S y) :=
  @ModuleCat.of (completedLocalRing S y) _ (stalkLimit S F y) _
    (@IsAdicComplete.completedModule
      ((S.U.toScheme).presheaf.stalk y) _ (stalkIdeal S y)
      (stalkLimit S F y) _ _ (stalkLimit_isAdicComplete S F y))

/-- The carrier of `completedStalk` is `stalkLimit`, with the canonical action supplied by its adic completeness. -/
theorem completedStalk_def (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (y : S.U) :
    completedStalk S F y =
      @ModuleCat.of (completedLocalRing S y) _ (stalkLimit S F y) _
        (@IsAdicComplete.completedModule
          ((S.U.toScheme).presheaf.stalk y) _ (stalkIdeal S y)
          (stalkLimit S F y) _ _ (stalkLimit_isAdicComplete S F y)) := rfl

/-- The extension of `S.I` to the completed local ring at `y`. -/
noncomputable def completedIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    Ideal (completedLocalRing S y) :=
  (stalkIdeal S y).map
    (algebraMap ((S.U.toScheme).presheaf.stalk y) (completedLocalRing S y))

/-- The completed ideal is obtained by the two successive canonical scalar extensions. -/
theorem completedIdeal_def (S : AffineAlgebraizationSetup A) (y : S.U) :
    completedIdeal S y = (stalkIdeal S y).map
      (algebraMap ((S.U.toScheme).presheaf.stalk y) (completedLocalRing S y)) := rfl

/-- The extension of the stalk maximal ideal to the `I`-adic completed local ring. -/
noncomputable def completedMaximalIdeal (S : AffineAlgebraizationSetup A) (y : S.U) :
    Ideal (completedLocalRing S y) :=
  (IsLocalRing.maximalIdeal ((S.U.toScheme).presheaf.stalk y)).map
    (algebraMap ((S.U.toScheme).presheaf.stalk y) (completedLocalRing S y))

/-- The completed maximal ideal is obtained by extension along the completion map. -/
theorem completedMaximalIdeal_def (S : AffineAlgebraizationSetup A) (y : S.U) :
    completedMaximalIdeal S y =
      (IsLocalRing.maximalIdeal ((S.U.toScheme).presheaf.stalk y)).map
        (algebraMap ((S.U.toScheme).presheaf.stalk y) (completedLocalRing S y)) := rfl

/-- Embed an extended natural number in the extended integers. -/
def enatToEInt (n : ℕ∞) : EInt :=
  (WithTop.map Int.ofNat n : WithTop ℤ)

/-- The value of the canonical embedding from `ℕ∞` to `EInt`. -/
theorem enatToEInt_apply (n : ℕ∞) :
    enatToEInt n = (WithTop.map Int.ofNat n : WithTop ℤ) := rfl

/-- A point of `Y` lying over `U`, regarded as the corresponding point of `U`. -/
def closedFiberOpenPoint (S : AffineAlgebraizationSetup A) (y : S.Y)
    (hy : S.y y ∈ S.U) : S.U :=
  ⟨S.y y, hy⟩

/-- The image in `X` of `closedFiberOpenPoint S y hy` is the original point of `Y`. -/
theorem closedFiberOpenPoint_image (S : AffineAlgebraizationSetup A) (y : S.Y)
    (hy : S.y y ∈ S.U) :
    S.U.ι (closedFiberOpenPoint S y hy) = S.y y := rfl

/-- The closed subset `Z ⊆ Y` cut out by the image of `S.a` in `A ⧸ S.I`. -/
noncomputable def algebraizationClosedSubset (S : AffineAlgebraizationSetup A) : Closeds S.Y :=
  (Scheme.idealSheafDataOfIdealOnSpec
    (S.a.map (Ideal.Quotient.mk S.I))).support

/-- The ideal-sheaf description of the closed subset `Z ⊆ Y`. -/
theorem algebraizationClosedSubset_def (S : AffineAlgebraizationSetup A) :
    algebraizationClosedSubset S =
      (Scheme.idealSheafDataOfIdealOnSpec
        (S.a.map (Ideal.Quotient.mk S.I))).support := rfl

/-- The distance `δ_Z^Y(y)`, computed wholly inside the closed scheme `Y`. -/
noncomputable def algebraizationDistance (S : AffineAlgebraizationSetup A) (y : S.Y) : ℕ∞ :=
  S.Y.distanceTo (algebraizationClosedSubset S) y

/-- Evaluating `algebraizationDistance` gives the distance inside `Y` to `Z`. -/
theorem algebraizationDistance_apply (S : AffineAlgebraizationSetup A) (y : S.Y) :
    algebraizationDistance S y = S.Y.distanceTo (algebraizationClosedSubset S) y := rfl

end AlgebraicGeometry.Scheme.CoherentFormalModules
