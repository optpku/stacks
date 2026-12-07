module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component

/-!
# Degree-forgetting projection of a constant simplicial Zariski site

For a topological space `X` viewed as a constant simplicial space, the forget-degree
functor `U ↦ U` from `X_{•,Zar}` to `X_Zar`, together with the associated cosimplicial
assembly of degreewise restrictions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

/-- The constant simplicial topological space with value `X`. -/
abbrev constSpace (X : TopCat.{u}) : SimplicialObject TopCat.{u} :=
  (const TopCat.{u}).obj X

/-- The constant simplicial space evaluates to `X` in every degree. -/
theorem constSpace_obj (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (constSpace X).obj n = X :=
  rfl

/-- The degree-forgetting functor `X_{•,Zar} ⥤ X_Zar`, `U ↦ U`. -/
def constProjection (X : TopCat.{u}) : zariskiSite (constSpace X) ⥤ Opens X where
  obj U := U.opens
  map f := homOfLE fun x hx ↦ f.mapsTo hx
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The object map of `constProjection` is the underlying open of a diagram open. -/
theorem constProjection_obj (X : TopCat.{u}) (U : zariskiSite (constSpace X)) :
    (constProjection X).obj U = U.opens :=
  rfl

/-- Identity-stage maps of the constant simplicial space are open inclusions. -/
theorem constProjection_map (X : TopCat.{u}) {U V : zariskiSite (constSpace X)} (f : U ⟶ V) :
    (constProjection X).map f = homOfLE fun x hx ↦ f.mapsTo hx :=
  rfl

/-- The degree-forgetting functor is continuous. -/
instance constProjection_isContinuous (X : TopCat.{u}) :
    (constProjection X).IsContinuous (zariskiTopology (constSpace X))
      (Opens.grothendieckTopology X) := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ _
    let V := DiagramOpens.ofOpens (constSpace X) (op ⦋0⦌) W
    let k₁ : V ⟶ Y₁ := DiagramOpens.homMk
      (SimplexCategory.const Y₁.base.unop ⦋0⦌ 0).op (fun _ h ↦ f₁.le h)
    let k₂ : V ⟶ Y₂ := DiagramOpens.homMk
      (SimplexCategory.const Y₂.base.unop ⦋0⦌ 0).op (fun _ h ↦ f₂.le h)
    have h : k₁ ≫ g₁ = k₂ ≫ g₂ := by
      apply DiagramOpens.Hom.ext
      apply Quiver.Hom.unop_inj
      exact Subsingleton.elim _ _
    exact hx k₁ k₂ hg₁ hg₂ h
  · constructor
    intro U S hS x hx
    obtain ⟨V, h, hV, hxV⟩ :=
      (DiagramOpens.mem_topology_iff (constSpace X) U S).mp hS x hx
    refine ⟨V, homOfLE h, ?_, hxV⟩
    exact Sieve.image_mem_functorPushforward (constProjection X) S hV

/-- The degree-forgetting functor is cocontinuous. -/
instance constProjection_isCocontinuous (X : TopCat.{u}) :
    (constProjection X).IsCocontinuous (zariskiTopology (constSpace X))
      (Opens.grothendieckTopology X) := by
  constructor
  intro U S hS
  let ι := Σ V : Opens X, {f : V ⟶ U.opens // S f}
  let V : ι → Opens X := fun i ↦ i.1
  let h : ∀ i, V i ≤ U.opens := fun i ↦ i.2.1.le
  have hcover : iSup V = U.opens := by
    apply le_antisymm (iSup_le h)
    intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hS x hx
    exact Opens.mem_iSup.mpr ⟨⟨W, f, hf⟩, hxW⟩
  let R : Presieve U := Presieve.ofArrows
    (fun i ↦ (DiagramOpens.fiber (constSpace X) U.base).obj (V i))
    (fun i ↦ DiagramOpens.homOfLE (h i))
  have hR : R ∈ DiagramOpens.precoverage (constSpace X) U :=
    ⟨ι, V, h, hcover, rfl⟩
  apply (zariskiTopology (constSpace X)).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hR)
  rw [Sieve.generate_le_iff]
  rintro W f ⟨i⟩
  exact i.2.2

/-- Forget-degree after degree-`c` inclusion is a continuous endofunctor of `Opens X`. -/
instance constSpace_fiber_comp_constProjection_isContinuous
    (X : TopCat.{u}) (c : SimplexCategoryᵒᵖ) :
    (DiagramOpens.fiber (constSpace X) c ⋙ constProjection X).IsContinuous
      (Opens.grothendieckTopology (X : Type u))
      (Opens.grothendieckTopology (X : Type u)) :=
  @Functor.isContinuous_comp _ _ _ _ _ _
    (DiagramOpens.fiber (constSpace X) c) (constProjection X)
    (Opens.grothendieckTopology X) (zariskiTopology (constSpace X))
    (Opens.grothendieckTopology X)
    (fiber_isContinuous (constSpace X) c) (constProjection_isContinuous X)

/-- The natural transformation of degree-`c` inclusions induced by a simplex operator. -/
def fiberStageNT (X : TopCat.{u}) {c d : SimplexCategoryᵒᵖ} (f : c ⟶ d) :
    DiagramOpens.fiber (constSpace X) c ⟶ DiagramOpens.fiber (constSpace X) d where
  app U := DiagramOpens.homMk f fun x hx ↦ hx
  naturality := by
    intro U V i
    apply DiagramOpens.Hom.ext
    change (𝟙 c) ≫ f = f ≫ (𝟙 d)
    simp

/-- Identity simplex operators induce identity fiber-stage natural transformations. -/
theorem fiberStageNT_id (X : TopCat.{u}) (c : SimplexCategoryᵒᵖ) :
    fiberStageNT X (𝟙 c) = 𝟙 (DiagramOpens.fiber (constSpace X) c) := by
  ext U
  apply DiagramOpens.Hom.ext
  rfl

/-- Fiber-stage natural transformations are functorial in simplex operators. -/
theorem fiberStageNT_comp (X : TopCat.{u}) {c d e : SimplexCategoryᵒᵖ} (f : c ⟶ d) (g : d ⟶ e) :
    fiberStageNT X (f ≫ g) =
      fiberStageNT X (c := c) (d := d) f ≫ fiberStageNT X (c := d) (d := e) g := by
  ext U
  apply DiagramOpens.Hom.ext
  rfl

/-- Degree-`c` inclusion followed by forget-degree is the identity on `Opens X`. -/
def fiber_comp_constProjection (X : TopCat.{u}) (c : SimplexCategoryᵒᵖ) :
    DiagramOpens.fiber (constSpace X) c ⋙ constProjection X ≅ 𝟭 (Opens X) where
  hom := { app := fun _ ↦ 𝟙 _, naturality := by intros; apply Subsingleton.elim }
  inv := { app := fun _ ↦ 𝟙 _, naturality := by intros; apply Subsingleton.elim }
  hom_inv_id := by ext; apply Subsingleton.elim
  inv_hom_id := by ext; apply Subsingleton.elim

/-- The underlying cosimplicial object of `toCosimplicial` on a single sheaf. -/
def toCosimplicialObj (X : TopCat.{u}) {A : Type (u + 1)} [Category.{u} A]
    (F : Sheaf (zariskiTopology (constSpace X)) A) :
    CosimplicialObject (Sheaf (Opens.grothendieckTopology X) A) where
  obj n := (sheafFiber (constSpace X) (op n) A).obj F
  map {n m} f :=
    (@Functor.sheafPushforwardContinuousNatTrans _ _ _ _
      (DiagramOpens.fiber (constSpace X) (op m))
      (DiagramOpens.fiber (constSpace X) (op n))
      (fiberStageNT X (c := op m) (d := op n) f.op) A _
      (Opens.grothendieckTopology X) (zariskiTopology (constSpace X))
      (fiber_isContinuous (constSpace X) (op m))
      (fiber_isContinuous (constSpace X) (op n))).app F
  map_id n := by
    apply Sheaf.hom_ext
    ext U
    change F.obj.map ((fiberStageNT X (𝟙 (op n))).app U.unop).op = 𝟙 _
    rw [fiberStageNT_id]
    simp
  map_comp f g := by
    apply Sheaf.hom_ext
    ext U
    change F.obj.map ((fiberStageNT X (f ≫ g).op).app U.unop).op =
      F.obj.map ((fiberStageNT X f.op).app U.unop).op ≫
        F.obj.map ((fiberStageNT X g.op).app U.unop).op
    rw [op_comp, fiberStageNT_comp]
    simp [Functor.map_comp]

/-- A sheaf on `X_{•,Zar}` determines a cosimplicial sheaf on `X` by restriction to each
degree. -/
def toCosimplicial (X : TopCat.{u}) (A : Type (u + 1)) [Category.{u} A] :
    Sheaf (zariskiTopology (constSpace X)) A ⥤
      CosimplicialObject (Sheaf (Opens.grothendieckTopology X) A) where
  obj F := toCosimplicialObj X F
  map α :=
    { app := fun n ↦ (sheafFiber (constSpace X) (op n) A).map α
      naturality := by
        intro n m f
        apply Sheaf.hom_ext
        ext U
        exact α.hom.naturality ((fiberStageNT X f.op).app U.unop).op }
  map_id F := by
    apply NatTrans.ext
    funext n
    exact (sheafFiber (constSpace X) (op n) A).map_id F
  map_comp α β := by
    apply NatTrans.ext
    funext n
    exact (sheafFiber (constSpace X) (op n) A).map_comp α β

/-- On objects, `toCosimplicial` evaluates as the degree-`n` component. -/
theorem toCosimplicial_obj (X : TopCat.{u}) {A : Type (u + 1)} [Category.{u} A]
    (F : Sheaf (zariskiTopology (constSpace X)) A) (n : SimplexCategory) :
    ((toCosimplicial X A).obj F).obj n = (sheafComponent (constSpace X) n.len A).obj F :=
  rfl

/-- Coface maps of `toCosimplicial.obj F` are the degree maps associated to
`SimplexCategory.δ`. -/
theorem toCosimplicial_δ (X : TopCat.{u}) {A : Type (u + 1)} [Category.{u} A]
    (F : Sheaf (zariskiTopology (constSpace X)) A) {n : ℕ} (i : Fin (n + 2)) :
    ((toCosimplicial X A).obj F).δ i =
      ((toCosimplicial X A).obj F).map (SimplexCategory.δ i) :=
  rfl

end CategoryTheory.SimplicialObject
