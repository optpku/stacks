module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.Acyclic.Left
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Bounds
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounds for Unbounded Left Derived Functors

This is the bounded-above dual of the right-derived bounds API.  It is stated for an arbitrary
realization of the left-derived universal property, while finite homological dimension is
measured by the canonical bounded-above derived degree.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.Homotopy

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]
  (LF : DerivedCategory A ⥤ DerivedCategory B)
  (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
    Functor.Homotopy.toDerived F)
  [hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]

include hLF

namespace TruncGE

variable [hColimits : PreservesFiniteColimits F]
  [hDefined : Functor.LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ))]

include hColimits hDefined

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 07K8 (4)(b): applying a left derived functor to lower truncation induces a
cohomology isomorphism throughout the retained range. -/
@[stacks 07K8]
theorem homologyMap_isIso
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    IsIso
      ((DerivedCategory.homologyFunctor B i).map
        (LF.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))) := by
  let H := DerivedCategory.homologyFunctor B i
  let G := LF ⋙ H
  change IsIso (G.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))
  have on_cochain (K : CochainComplex A ℤ) :
      IsIso (G.map ((DerivedCategory.TStructure.t.truncGEπ b).app (DerivedCategory.Q.obj K))) := by
    let q := HomotopyCategory.quotient A (up ℤ)
    let p := K.πTruncGE b
    haveI : IsIso (H.map (LF.map (DerivedCategory.Qh.map (q.map p)))) :=
      (LeftDerived.Value.modelIso.isIso_map_iff_of_isLocalization
        (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
        DerivedCategory.Qh LF ε H (q.map p)).2
          (LeftDerived.Value.TruncGE.homologyMap_isIso F K b i hi)
    haveI : IsIso (G.map ((HomotopyCategory.quotient A (up ℤ) ⋙ DerivedCategory.Qh).map p)) := by
      change IsIso (H.map (LF.map (DerivedCategory.Qh.map (q.map p))))
      infer_instance
    haveI : IsIso (G.map ((DerivedCategory.quotientCompQhIso A).hom.app K) ≫
        G.map (DerivedCategory.Q.map p)) := by
      rw [← G.map_comp, ← (DerivedCategory.quotientCompQhIso A).hom.naturality, G.map_comp]
      infer_instance
    haveI : IsIso (G.map (DerivedCategory.Q.map p)) :=
      IsIso.of_isIso_comp_left (G.map ((DerivedCategory.quotientCompQhIso A).hom.app K)) _
    haveI : IsIso (G.map (DerivedCategory.Q.map (K.πTruncGE b))) := by
      change IsIso (G.map (DerivedCategory.Q.map p))
      infer_instance
    haveI : IsIso (G.map ((DerivedCategory.TStructure.t.truncGEπ b).app
        (DerivedCategory.Q.obj K)) ≫ G.map (DerivedCategory.TruncGE.qHom K b)) := by
      rw [← G.map_comp, DerivedCategory.TruncGE.qHom_fac]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (G.map (DerivedCategory.TruncGE.qHom K b))
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) E
  letI := on_cochain K
  have hn : e.hom ≫ (DerivedCategory.TStructure.t.truncGEπ b).app E =
      (DerivedCategory.TStructure.t.truncGEπ b).app (DerivedCategory.Q.obj K) ≫
        (DerivedCategory.TStructure.t.truncGE b).map e.hom :=
    (DerivedCategory.TStructure.t.truncGEπ b).naturality e.hom
  haveI : IsIso (G.map e.hom ≫ G.map ((DerivedCategory.TStructure.t.truncGEπ b).app E)) := by
    rw [← G.map_comp, hn, G.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (G.map e.hom) _

/-- The lower-truncation homology comparison has zero kernel inclusion. This is the
equality used to descend the identity through its coimage. -/
theorem homologyMap_kernelι_eq_zero
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    kernel.ι ((DerivedCategory.homologyFunctor B i).map
      (LF.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))) = 0 := by
  letI := homologyMap_isIso F LF ε E b i hi
  exact kernel.ι_of_mono _

/-- The lower-truncation homology comparison has zero cokernel projection. This is the
equality used to lift the identity through its image. -/
theorem homologyMap_cokernelπ_eq_zero
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    cokernel.π ((DerivedCategory.homologyFunctor B i).map
      (LF.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))) = 0 := by
  letI := homologyMap_isIso F LF ε E b i hi
  exact cokernel.π_of_epi _

set_option backward.isDefEq.respectTransparency false in
/-- The lower-truncation comparison, with inverse obtained from native kernel and cokernel
universal maps and the abelian coimage/image comparison. -/
@[stacks 07K8]
noncomputable def homologyIso
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    (DerivedCategory.homologyFunctor B i).obj
        (LF.obj ((𝟭 (DerivedCategory A)).obj E)) ≅
      (DerivedCategory.homologyFunctor B i).obj
        (LF.obj ((DerivedCategory.TStructure.t.truncGE b).obj E)) := by
  let f := (DerivedCategory.homologyFunctor B i).map
    (LF.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))
  have hk : kernel.ι f = 0 := homologyMap_kernelι_eq_zero F LF ε E b i hi
  have hc : cokernel.π f = 0 := homologyMap_cokernelπ_eq_zero F LF ε E b i hi
  let c : (DerivedCategory.homologyFunctor B i).obj
      (LF.obj ((𝟭 (DerivedCategory A)).obj E)) ≅ Abelian.coimage f :=
    { hom := Abelian.coimage.π f
      inv := cokernel.desc (kernel.ι f) (𝟙 _) (by rw [Category.comp_id, hk])
      hom_inv_id := cokernel.π_desc _ _ _
      inv_hom_id := by
        apply (cancel_epi (Abelian.coimage.π f)).1
        simp only [← Category.assoc, cokernel.π_desc, Category.id_comp, Category.comp_id] }
  let k : Abelian.image f ≅
      (DerivedCategory.homologyFunctor B i).obj
        (LF.obj ((DerivedCategory.TStructure.t.truncGE b).obj E)) :=
    { hom := Abelian.image.ι f
      inv := kernel.lift (cokernel.π f) (𝟙 _) (by rw [Category.id_comp, hc])
      hom_inv_id := by
        apply (cancel_mono (Abelian.image.ι f)).1
        simp only [Category.assoc, kernel.lift_ι, Category.id_comp, Category.comp_id]
      inv_hom_id := kernel.lift_ι _ _ _ }
  let e := c ≪≫ Abelian.coimageIsoImage f ≪≫ k
  have he : e.hom = f := Abelian.coimage_image_factorisation f
  exact
    { hom := f
      inv := e.inv
      hom_inv_id := by rw [← he]; exact e.hom_inv_id
      inv_hom_id := by rw [← he]; exact e.inv_hom_id }

/-- The inverse comparison lifts the identity to the image, passes to the coimage through
Mathlib's abelian comparison, and descends to the source. -/
@[stacks 07K8]
theorem homologyIso_inv
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    let f := (DerivedCategory.homologyFunctor B i).map
      (LF.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))
    (homologyIso F LF ε E b i hi).inv =
      kernel.lift (cokernel.π f) (𝟙 _)
          (by rw [Category.id_comp, homologyMap_cokernelπ_eq_zero F LF ε E b i hi]) ≫
        (Abelian.coimageIsoImage f).inv ≫
          cokernel.desc (kernel.ι f) (𝟙 _)
            (by rw [Category.comp_id, homologyMap_kernelι_eq_zero F LF ε E b i hi]) := by
  simp only [homologyIso, Iso.trans_inv, Category.assoc]

/-- The forward map of `homologyIso` is the mapped lower-truncation comparison. -/
@[simp]
theorem homologyIso_hom
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    (homologyIso F LF ε E b i hi).hom =
      (DerivedCategory.homologyFunctor B i).map
        (LF.map ((DerivedCategory.TStructure.t.truncGEπ b).app E)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The lower-truncation cohomology isomorphisms are natural in the derived object. -/
@[reassoc, stacks 07K8 "lower-truncation left-derived homology comparison naturality"]
theorem homologyIso_hom_naturality
    {E E' : DerivedCategory A} (f : E ⟶ E') (b i : ℤ) (hi : b ≤ i) :
    (DerivedCategory.homologyFunctor B i).map (LF.map f) ≫
        (homologyIso F LF ε E' b i hi).hom =
      (homologyIso F LF ε E b i hi).hom ≫
        (DerivedCategory.homologyFunctor B i).map
          (LF.map ((DerivedCategory.TStructure.t.truncGE b).map f)) := by
  simpa only [homologyIso_hom, Functor.comp_map, Functor.map_comp, Functor.id_map,
    Functor.comp_obj, Functor.id_obj] using
    congrArg ((LF ⋙ DerivedCategory.homologyFunctor B i).map)
      ((DerivedCategory.TStructure.t.truncGEπ b).naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse lower-truncation cohomology comparisons are natural in the derived object. -/
@[reassoc, stacks 07K8 "inverse lower-truncation left-derived homology comparison naturality"]
theorem homologyIso_inv_naturality
    {E E' : DerivedCategory A} (f : E ⟶ E') (b i : ℤ) (hi : b ≤ i) :
    (homologyIso F LF ε E b i hi).inv ≫
        (DerivedCategory.homologyFunctor B i).map (LF.map f) =
      (DerivedCategory.homologyFunctor B i).map
          (LF.map ((DerivedCategory.TStructure.t.truncGE b).map f)) ≫
        (homologyIso F LF ε E' b i hi).inv := by
  apply (cancel_mono (homologyIso F LF ε E' b i hi).hom).1
  simp only [Category.assoc]
  rw [homologyIso_hom_naturality]
  simp only [Functor.id_obj, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end TruncGE

/-- An unbounded left derived functor preserves every upper cohomological bound. -/
@[stacks 07K8]
theorem mapsLE
    [Functor.LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))] :
    Functor.TStructure.MapsLE LF DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t 0 := by
  intro E a hE
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) E
  haveI := hE
  haveI : (DerivedCategory.Q.obj K).IsLE a :=
    DerivedCategory.TStructure.t.isLE_of_iso e.symm a
  have hK : K.IsLE a := (DerivedCategory.isLE_Q_obj_iff K a).mp inferInstance
  haveI := LeftDerived.Value.isLE_of_model F LF ε K a hK
  simpa only [add_zero] using
    DerivedCategory.TStructure.t.isLE_of_iso (LF.mapIso e) a

set_option backward.isDefEq.respectTransparency false in
/-- The first arrow of a distinguished triangle induces a left-derived homology isomorphism
when the third value vanishes in the two adjacent degrees. Only the first two pointwise
comparison squares are used, so the assertion remains anchored to the supplied model. -/
theorem homologyMap_mor₁_isIso_of_isZero
    [Functor.LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang (DerivedCategory A)) (i : ℤ)
    (h₀ : IsZero ((DerivedCategory.homologyFunctor B (i - 1)).obj (LF.obj T.obj₃)))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor B i).obj (LF.obj T.obj₃))) :
    IsIso ((DerivedCategory.homologyFunctor B i).map (LF.map T.mor₁)) := by
  let S := HomotopyCategory.quasiIso A (up ℤ)
  let L : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let G := Functor.Homotopy.toDerived F
  letI : L.mapArrow.EssSurj := Localization.essSurj_mapArrow L S
  obtain ⟨U, e, hU⟩ := (Functor.distTriang_iff L T).mp hT
  have hV := Functor.LeftDerived.DefinedAt.Triangle.valueDistinguished (F := G) (S := S) U hU
  let eloc := Localization.compUniqFunctor S.Q L S
  let M := (Localization.uniq S.Q L S).functor
  let β : S.Q ⋙ (M ⋙ LF) ⟶ G :=
    (Functor.associator S.Q M LF).inv ≫ Functor.whiskerRight eloc.hom LF ≫ ε
  letI : LF.IsRightKanExtension ε := Functor.IsLeftDerivedFunctor.isRightKanExtension LF ε S
  letI : (M ⋙ LF).IsRightKanExtension β :=
    (Functor.isRightKanExtension_iff_postcomp₁ M eloc ε).mp inferInstance
  letI : (M ⋙ LF).IsLeftDerivedFunctor β S :=
    (Functor.isLeftDerivedFunctor_iff_isRightKanExtension (M ⋙ LF) β S).mpr inferInstance
  let e₃ : LF.obj T.obj₃ ≅ LeftDerived.Value.obj G S U.obj₃ :=
    LF.mapIso (Triangle.π₃.mapIso e) ≪≫
      (LF.mapIso (eloc.app U.obj₃)).symm ≪≫
        LeftDerived.Value.modelIso G S (M ⋙ LF) β U.obj₃
  have hz₀ : IsZero ((DerivedCategory.homologyFunctor B (i - 1)).obj
      (LeftDerived.Value.obj G S U.obj₃)) :=
    h₀.of_iso ((DerivedCategory.homologyFunctor B (i - 1)).mapIso e₃).symm
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor B i).obj
      (LeftDerived.Value.obj G S U.obj₃)) :=
    h₁.of_iso ((DerivedCategory.homologyFunctor B i).mapIso e₃).symm
  haveI : Mono ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map G S U.mor₁)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      (LeftDerived.Value.triangle G S U) hV (i - 1) i).2 (hz₀.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map G S U.mor₁)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
      (LeftDerived.Value.triangle G S U) hV i).2 (hz₁.eq_of_tgt _ _)
  haveI : IsIso ((DerivedCategory.homologyFunctor B i).map (LF.map (L.map U.mor₁))) :=
    (LeftDerived.Value.modelIso.isIso_map_iff_of_isLocalization G S L LF ε
      (DerivedCategory.homologyFunctor B i) U.mor₁).2 (isIso_of_mono_of_epi _)
  let H := LF ⋙ DerivedCategory.homologyFunctor B i
  let e₁ := Triangle.π₁.mapIso e
  let e₂ := Triangle.π₂.mapIso e
  have heq : H.map T.mor₁ ≫ H.map e₂.hom = H.map e₁.hom ≫ H.map (L.map U.mor₁) := by
    change H.map T.mor₁ ≫ H.map e.hom.hom₂ =
      H.map e.hom.hom₁ ≫ H.map (L.mapTriangle.obj U).mor₁
    simpa only [Functor.map_comp] using congrArg H.map e.hom.comm₁
  haveI : IsIso (H.map (L.map U.mor₁)) := by
    change IsIso ((DerivedCategory.homologyFunctor B i).map (LF.map (L.map U.mor₁)))
    infer_instance
  haveI : IsIso (H.map T.mor₁ ≫ H.map e₂.hom) := by
    rw [heq]
    infer_instance
  change IsIso (H.map T.mor₁)
  exact IsIso.of_isIso_comp_right _ (H.map e₂.hom)

end CategoryTheory.Functor.LeftDerived.Homotopy

namespace CategoryTheory.Functor.LeftAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteColimits F]
  [(LeftAcyclic.Bounded F).HasEpiCover]
  (LF : DerivedCategory A ⥤ DerivedCategory B)
  (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
    Functor.Homotopy.toDerived F)
  [hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]

include hLF

namespace Vanishes

set_option backward.isDefEq.respectTransparency false in
/-- Finite left-derived dimension `n` shifts lower cohomological bounds by at most `1 - n`. -/
@[stacks 07K8]
theorem mapsGE
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n) :
    Functor.TStructure.MapsGE LF DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t (1 - (n : ℤ)) := by
  intro E a hE
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) E
  haveI := hE
  haveI : (DerivedCategory.Q.obj K).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have hK : ∀ j : ℤ, j < a → K.ExactAt j := by
    intro j hj
    apply (HomologicalComplex.exactAt_iff_isZero_homology K j).2
    exact ((DerivedCategory.isGE_iff _ a).1 inferInstance j hj).of_iso
      ((DerivedCategory.homologyFunctorFactors A j).app K).symm
  change (LF.obj E).IsGE (a + (1 - (n : ℤ)))
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (isZero_homology_leftDerived_of_exact_below F LF ε n h_n K a i hK
    (by omega)).of_iso ((DerivedCategory.homologyFunctor B i).mapIso (LF.mapIso e)).symm

namespace TruncLE

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 07K8 (4)(a): if the bounded-above left derived functor vanishes in degree `n`,
truncating above `a + n - 1` does not change left-derived cohomology in degrees at most `a`. -/
@[stacks 07K8]
theorem homologyMap_isIso
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :
    IsIso
      ((DerivedCategory.homologyFunctor B i).map
        (LF.map
          ((DerivedCategory.TStructure.t.truncLEι (a + (n : ℤ) - 1)).app E))) := by
  letI := everywhereDefined_of_vanishes F n h_n
  let c := a + (n : ℤ) - 1
  let T := (DerivedCategory.TStructure.t.triangleLTGE (c + 1)).obj E
  have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished (c + 1) E
  haveI : (LF.obj T.obj₃).IsGE ((c + 1) + (1 - (n : ℤ))) :=
    mapsGE F LF ε n h_n T.obj₃ (c + 1) inferInstance
  have hz₀ := DerivedCategory.isZero_of_isGE (LF.obj T.obj₃)
    ((c + 1) + (1 - (n : ℤ))) (i - 1) (by dsimp [c]; omega)
  have hz₁ := DerivedCategory.isZero_of_isGE (LF.obj T.obj₃)
    ((c + 1) + (1 - (n : ℤ))) i (by dsimp [c]; omega)
  exact LeftDerived.Homotopy.homologyMap_mor₁_isIso_of_isZero F LF ε T hT i hz₀ hz₁

/-- The cohomology comparison obtained from upper truncation under finite left-derived
dimension. -/
@[stacks 07K8]
noncomputable def homologyIso
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :=
  @asIso _ _ _ _
    ((DerivedCategory.homologyFunctor B i).map
      (LF.map
        ((DerivedCategory.TStructure.t.truncLEι (a + (n : ℤ) - 1)).app E)))
    (homologyMap_isIso F LF ε n h_n E a i hi)

/-- The forward map of `homologyIso` is the mapped upper-truncation comparison. -/
@[simp]
theorem homologyIso_hom
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :
    (homologyIso F LF ε n h_n E a i hi).hom =
      (DerivedCategory.homologyFunctor B i).map
        (LF.map
          ((DerivedCategory.TStructure.t.truncLEι (a + (n : ℤ) - 1)).app E)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The finite-dimensional upper-truncation cohomology isomorphisms are natural in the
derived object. -/
@[reassoc, stacks 07K8 "finite-dimensional upper-truncation homology comparison naturality"]
theorem homologyIso_hom_naturality
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    {E E' : DerivedCategory A} (f : E ⟶ E') (a i : ℤ) (hi : i ≤ a) :
    (DerivedCategory.homologyFunctor B i).map
          (LF.map ((DerivedCategory.TStructure.t.truncLE
            (a + (n : ℤ) - 1)).map f)) ≫
        (homologyIso F LF ε n h_n E' a i hi).hom =
      (homologyIso F LF ε n h_n E a i hi).hom ≫
        (DerivedCategory.homologyFunctor B i).map (LF.map f) := by
  simpa only [homologyIso_hom, Functor.comp_map, Functor.map_comp, Functor.id_map,
    Functor.comp_obj, Functor.id_obj] using
    congrArg ((LF ⋙ DerivedCategory.homologyFunctor B i).map)
      ((DerivedCategory.TStructure.t.truncLEι (a + (n : ℤ) - 1)).naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse finite-dimensional upper-truncation cohomology comparisons are natural in the
derived object. -/
@[reassoc, stacks 07K8
  "inverse finite-dimensional upper-truncation homology comparison naturality"]
theorem homologyIso_inv_naturality
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    {E E' : DerivedCategory A} (f : E ⟶ E') (a i : ℤ) (hi : i ≤ a) :
    (homologyIso F LF ε n h_n E a i hi).inv ≫
        (DerivedCategory.homologyFunctor B i).map
          (LF.map ((DerivedCategory.TStructure.t.truncLE
            (a + (n : ℤ) - 1)).map f)) =
      (DerivedCategory.homologyFunctor B i).map (LF.map f) ≫
        (homologyIso F LF ε n h_n E' a i hi).inv := by
  apply (cancel_mono (homologyIso F LF ε n h_n E' a i hi).hom).1
  simp only [Category.assoc]
  rw [homologyIso_hom_naturality]
  simp only [Functor.id_obj, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end TruncLE

/-- Finite left-derived dimension `n` gives cohomological amplitude `[1 - n, 0]`. -/
@[stacks 07K8]
theorem hasAmplitude
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n) :
    Functor.TStructure.HasAmplitude LF DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t (1 - (n : ℤ)) 0 := by
  letI := everywhereDefined_of_vanishes F n h_n
  exact ⟨mapsGE F LF ε n h_n, LeftDerived.Homotopy.mapsLE F LF ε⟩

end Vanishes

end CategoryTheory.Functor.LeftAcyclic.Unbounded
